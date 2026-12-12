# frozen_string_literal: true

# Inspect one declared method body. Never load the supplied Ruby file.
require "prism"
require_relative "method"
require_relative "tuples"
require_relative "origins"

module TupleStore
  module_function

  def definition(text, owner, name)
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid Ruby" unless parsed.success? && text.valid_encoding?
    klass = Reader.only(parsed.value.statements.body, "class")
    unless klass.is_a?(Prism::ClassNode) && klass.constant_path.slice == owner && !klass.superclass &&
           klass.body.is_a?(Prism::StatementsNode) && klass.body.body.all? { _1.is_a?(Prism::DefNode) && !_1.receiver }
      raise ArgumentError, "expected a single class containing ordinary instance methods"
    end
    method = Reader.only(klass.body.body.select { _1.name.to_s == name }, "method")
    params = method.parameters
    unless params && params.requireds.size == 2 && params.compact_child_nodes.size == 2 &&
           params.requireds.all? { _1.is_a?(Prism::RequiredParameterNode) } && method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected two required parameters and a plain body"
    end
    names = params.requireds.map(&:name)
    raise ArgumentError, "ambiguous parameters" unless names.uniq.size == 2
    [method, names]
  end

  def extract(text, owner, name)
    method, names = definition(text, owner, name)
    statements = method.body.body
    copies = Origins.copies(statements[0...-1])
    index, order = assignment(statements.last, names, copies)
    raise ArgumentError, "expected a store from the second parameter into the first" unless order == [0, 1]
    index
  end

  def assignment(call, names, copies)
    unless call.is_a?(Prism::CallNode) && call.name == :[]= && !call.block &&
           !call.call_operator_loc && call.receiver.is_a?(Prism::LocalVariableReadNode) &&
           call.receiver.depth.zero? && call.arguments&.arguments&.size == 2
      raise ArgumentError, "expected an indexed assignment to the first parameter"
    end
    index, rhs = call.arguments.arguments
    unless index.is_a?(Prism::IntegerNode) && index.value >= 0 &&
           rhs.is_a?(Prism::LocalVariableReadNode) && rhs.depth.zero?
      raise ArgumentError, "expected a nonnegative literal index and the second parameter"
    end
    [index.value, Origins.positions(names, copies, [call.receiver.name, rhs.name])]
  end

  # Only the receiver type requirement of Integer#bit_length is modeled.
  def observation(tail, names, copies, position)
    last = tail.last
    unless last.is_a?(Prism::CallNode) && last.name == :bit_length && last.call_operator == "." &&
           !last.arguments && !last.block
      raise ArgumentError, "expected a final array[index].bit_length"
    end
    read = last.receiver
    unless read.is_a?(Prism::CallNode) && read.name == :[] && !read.call_operator_loc && !read.block &&
           read.receiver.is_a?(Prism::LocalVariableReadNode) && read.receiver.depth.zero?
      raise ArgumentError, "expected a local array read"
    end
    index = Reader.only(read.arguments&.arguments, "read index")
    raise ArgumentError, "expected a nonnegative index" unless index.is_a?(Prism::IntegerNode) && index.value >= 0
    final = copies + Origins.copies(tail[0...-1])
    unless Origins.positions(names, final, [read.receiver.name]) == [position]
      raise ArgumentError, "the read does not refer to the forwarded array"
    end
    index.value
  end

  # Inspect the first call, optionally preceded by one store of the same value.
  def from_caller(selector, ruby, signature, observe: false)
    owner, kind, name = MethodContract.selector(selector)
    raise ArgumentError, "expected an instance method" unless kind == :instance
    body, names = definition(ruby, owner, name)
    statements = body.body.body.dup
    copies = []
    # Resolve each read at its own point. A later rebinding cannot change
    # which array the preceding assignment mutated.
    prior_index = prior_order = nil
    loop do
      while statements.first.is_a?(Prism::LocalVariableWriteNode)
        copies.concat(Origins.copies([statements.shift]))
      end
      first = statements.first
      break unless first.is_a?(Prism::CallNode) && first.name == :[]=
      raise ArgumentError, "expected at most one prior store" if prior_index
      prior_index, prior_order = assignment(statements.shift, names, copies)
    end
    call = statements.first
    unless call.is_a?(Prism::CallNode) && !call.receiver && !call.block && call.name.to_s != name &&
           call.arguments&.arguments&.size == 2 &&
           call.arguments.arguments.all? { _1.is_a?(Prism::LocalVariableReadNode) && _1.depth.zero? }
      raise ArgumentError, "expected a direct forwarding call at entry or after one store"
    end
    order = Origins.positions(names, copies, call.arguments.arguments.map(&:name))
    raise ArgumentError, "expected both parameters once" unless [[0, 1], [1, 0]].include?(order)
    fn = Reader.method_type(MethodContract.owner(signature, owner), name)
    raise ArgumentError, "expected two caller parameters" unless fn.required_positionals.size == 2
    tuple, rhs = order.map { fn.required_positionals.fetch(_1).type }
    if prior_order && prior_order != order
      raise ArgumentError, "prior store and call must use the same array and value"
    end
    read = observation(statements.drop(1), names, copies, order.first) if observe
    result = check("#{owner}##{call.name}", ruby, signature, tuple, forwarded: rhs, prior: prior_index, read:)
    result.merge(caller: selector, positions: order, line: call.location.start_line, tuple: tuple.to_s, value: rhs.to_s)
  end

  def check(selector, ruby, signature, source, forwarded: nil, prior: nil, read: nil)
    owner, kind, name = MethodContract.selector(selector)
    raise ArgumentError, "expected an instance method" unless kind == :instance
    i = extract(ruby, owner, name)
    decl = MethodContract.owner(signature, owner)
    raise ArgumentError, "expected a class" unless decl.is_a?(RBS::AST::Declarations::Class)
    fun = Reader.method_type(decl, name)
    unless fun.required_positionals.size == 2 && fun.return_type.is_a?(RBS::Types::Bases::Void)
      raise ArgumentError, "expected (tuple, value) -> void"
    end
    array, value = fun.required_positionals.map(&:type)
    a = Tuples.encode(source.is_a?(String) ? Scalars.parse(source) : source)
    b = Tuples.encode(array)
    raise ArgumentError, "index outside the fixed tuple" unless i < a.size && i < b.size
    parameter = [Reader.domain(value)]
    rhs = forwarded ? [Reader.domain(forwarded)] : parameter
    inputs = {}
    entry = a.dup
    if prior
      raise ArgumentError, "invalid prior store" unless forwarded && prior < a.size
      inputs[:prior_write] = [rhs, [a.fetch(prior)]]
      entry[prior] = rhs.first
    end
    inputs[:read] = [entry, b]
    inputs[:value_argument] = [rhs, parameter] if forwarded
    inputs[:declared_write] = [rhs, [b.fetch(i)]]
    inputs[:caller_write] = [rhs, [a.fetch(i)]]
    if read
      raise ArgumentError, "read outside the fixed tuple" unless read < a.size
      observed = [i, prior].include?(read) ? rhs : [a.fetch(read)]
      inputs[:receiver] = [observed, [Reader.domain(Scalars.parse("Integer"))]]
    end
    rows = oracle(inputs.map { |id, (s, t)| { id: id.to_s, source: s, target: t, access: "read" } }, "--tuple")
    failure = rows.find { !_1.fetch("ok") }
    result = { method: selector, index: i, status: failure ? failure.fetch("id") : "preserved",
               sha256: [ruby, signature].map { Digest::SHA256.hexdigest(_1) } }
    result[:prior_index] = prior if prior
    result[:read_index] = read if read
    if failure
      xs = failure.fetch("witness")
      result[:witness] = failure.fetch("id") == "read" ? { tuple: xs } : { value: xs.fetch(0) }
    end
    result
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/tuple_store.rb Owner#method SOURCE.rb SIGNATURE.rbs CALLER_TUPLE or (--caller | --bit-length) Owner#method SOURCE.rb SIGNATURE.rbs" unless ARGV.size == 4
  begin
    if %w[--caller --bit-length].include?(ARGV.first)
      _, selector, ruby, sig = ARGV
      result = TupleStore.from_caller(selector, File.read(ruby), File.read(sig), observe: ARGV.first == "--bit-length")
    else
      selector, ruby, sig, caller_type = ARGV
      result = TupleStore.check(selector, File.read(ruby), File.read(sig), caller_type)
    end
    puts JSON.generate(result)
    exit(result[:status] == "preserved" ? 0 : 1)
  rescue SystemCallError, ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
