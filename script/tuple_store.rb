# frozen_string_literal: true

# Inspect one declared method body. Never load the supplied Ruby file.
require "prism"
require_relative "method"
require_relative "tuples"
require_relative "nested_call"

module TupleStore
  module_function

  def definition(text, owner, name, consumer: false)
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid Ruby" unless parsed.success? && text.valid_encoding?
    klass = Reader.only(parsed.value.statements.body, "class")
    unless klass.is_a?(Prism::ClassNode) && klass.constant_path.slice == owner && !klass.superclass &&
           klass.body.is_a?(Prism::StatementsNode) && klass.body.body.all? { _1.is_a?(Prism::DefNode) && !_1.receiver }
      raise ArgumentError, "expected a single class containing ordinary instance methods"
    end
    method = Reader.only(klass.body.body.select { _1.name.to_s == name }, "method")
    params = method.parameters
    unless params && (consumer ? params.requireds.size >= 3 : params.requireds.size == 2) &&
           params.compact_child_nodes == params.requireds &&
           params.requireds.all? { _1.is_a?(Prism::RequiredParameterNode) } && method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a fixed positional parameter list and a plain body"
    end
    names = params.requireds.map(&:name)
    raise ArgumentError, "ambiguous parameters" unless names.uniq == names
    [method, names]
  end

  def extract(text, owner, name, guarded:)
    method, names = definition(text, owner, name)
    statements = method.body.body
    if guarded
      guard = statements.find { _1.is_a?(Prism::IfNode) }
      unless statements.size == 2 && guard && guard.slice == "raise ::ArgumentError if #{names.last}.nil?" &&
             guard.predicate.is_a?(Prism::CallNode) &&
             guard.predicate.receiver.is_a?(Prism::LocalVariableReadNode) &&
             guard.predicate.receiver.name == names.last
        raise ArgumentError, "expected one nil guard before or after the store"
      end
      location = statements.first.equal?(guard) ? :before : :after
      statements = statements.reject { _1.equal?(guard) }
    end
    copies = Origins.copies(statements[0...-1])
    index, order = assignment(statements.last, names, copies)
    raise ArgumentError, "expected a store from the second parameter into the first" unless order == [0, 1]
    [index, location]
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

  def observation(tail, names, copies, order, types, signature, consumer:)
    last = tail.last
    final = copies + Origins.copies(tail[0...-1])
    if consumer
      read = NestedCall.unary(last)
      position = Origins.positions(names, final, [last.receiver.name]).first
      raise ArgumentError, "expected an independent consumer parameter" if order.include?(position)
      sink = NestedCall.call(last, position, types)
      expected = Reader.parameter(Reader.declarations(signature), *Reader.selector(sink.fetch(:selector)))
      sink = sink.merge(parameter: expected.to_s, parameter_span: NestedCall.type_span(expected))
    else
      unless last.is_a?(Prism::CallNode) && last.name == :bit_length && last.call_operator == "." &&
             !last.arguments && !last.block
        raise ArgumentError, "expected a final array[index].bit_length"
      end
      read = last.receiver
      expected = Scalars.parse("Integer")
    end
    unless read.is_a?(Prism::CallNode) && read.name == :[] && !read.call_operator_loc && !read.block &&
           read.receiver.is_a?(Prism::LocalVariableReadNode) && read.receiver.depth.zero?
      raise ArgumentError, "expected a local array read"
    end
    index = Reader.only(read.arguments&.arguments, "read index")
    raise ArgumentError, "expected a nonnegative index" unless index.is_a?(Prism::IntegerNode) && index.value >= 0
    unless Origins.positions(names, final, [read.receiver.name]) == [order.first]
      raise ArgumentError, "the read does not refer to the forwarded array"
    end
    [index.value, Reader.domain(expected), sink]
  end

  # The saved local and the array binding must survive to the cleanup
  # on both paths, including an exception before the last local copy.
  def cleanup(statements, names)
    save, block = statements
    unless statements.size == 2 && save.is_a?(Prism::LocalVariableWriteNode) &&
           !names.include?(save.name) && save.depth.zero? &&
           block.is_a?(Prism::BeginNode) && block.begin_keyword_loc && block.statements &&
           !block.rescue_clause && !block.else_clause && block.ensure_clause
      raise ArgumentError, "expected a fresh saved local and begin/ensure"
    end
    read = save.value
    unless read.is_a?(Prism::CallNode) && read.name == :[] && !read.block && !read.call_operator_loc &&
           read.receiver.is_a?(Prism::LocalVariableReadNode) && read.receiver.depth.zero? &&
           names.include?(read.receiver.name)
      raise ArgumentError, "expected a saved parameter element"
    end
    array = read.receiver.name
    index = Reader.only(read.arguments&.arguments, "saved index")
    restore = Reader.only(block.ensure_clause.statements&.body, "restoration")
    slot, order = assignment(restore, names + [save.name], [])
    unless index.is_a?(Prism::IntegerNode) && index.value == slot && order == [names.index(array), names.length]
      raise ArgumentError, "expected the saved value restored to its original slot"
    end
    body = block.statements.body
    if body.any? { _1.is_a?(Prism::LocalVariableWriteNode) && [save.name, array].include?(_1.name) }
      raise ArgumentError, "cleanup binding reassigned"
    end
    [body.dup, names.index(array), slot]
  end

  # Inspect the first call, optionally preceded by one store of the same value.
  def from_caller(selector, ruby, signature, observe: false, guarded: false, restore: false)
    owner, kind, name = MethodContract.selector(selector)
    raise ArgumentError, "expected an instance method" unless kind == :instance
    consumer = observe == :consumer
    body, names = definition(ruby, owner, name, consumer:)
    statements = body.body.body.dup
    statements, saved_position, slot = cleanup(statements, names) if restore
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
    raise ArgumentError, "expected distinct forwarded parameters" unless order.uniq.size == 2
    fn = Reader.method_type(MethodContract.owner(signature, owner), name)
    raise ArgumentError, "caller parameter count differs from RBS" unless fn.required_positionals.size == names.size
    tuple, rhs = order.map { fn.required_positionals.fetch(_1).type }
    if restore && (order.first != saved_position || slot >= Tuples.encode(tuple).size)
      raise ArgumentError, "expected an in-bounds restoration on the forwarded array"
    end
    if prior_order && prior_order != order
      raise ArgumentError, "prior store and call must use the same array and value"
    end
    if observe
      read, expected, sink = observation(statements.drop(1), names, copies, order, fn.required_positionals, signature, consumer:)
    end
    result = check("#{owner}##{call.name}", ruby, signature, tuple, forwarded: rhs, prior: prior_index, read:, expected:, sink:, guarded:)
    result[:restore] = slot if restore
    result.merge(caller: selector, positions: order, line: call.location.start_line, tuple: tuple.to_s, value: rhs.to_s)
  end

  def check(selector, ruby, signature, source, forwarded: nil, prior: nil, read: nil, expected: nil, sink: nil, guarded: false)
    owner, kind, name = MethodContract.selector(selector)
    raise ArgumentError, "expected an instance method" unless kind == :instance
    i, guard = extract(ruby, owner, name, guarded:)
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
    # Prior writes and argument checks precede the guard. Only a
    # successful path reaches the downstream consumer.
    normal = guard ? [rhs.first.merge(nullable: false)] : rhs
    stored = guard == :before ? normal : rhs
    inputs[:declared_write] = [stored, [b.fetch(i)]]
    inputs[:caller_write] = [stored, [a.fetch(i)]]
    if read
      raise ArgumentError, "read outside the fixed tuple" unless read < a.size
      observed = [i, prior].include?(read) ? normal : [a.fetch(read)]
      inputs[sink ? :consumer : :receiver] = [observed, [expected]]
    end
    rows = oracle(inputs.map { |id, (s, t)| { id: id.to_s, source: s, target: t, access: "read" } }, "--tuple")
    failure = rows.find { !_1.fetch("ok") }
    result = { method: selector, index: i, status: failure ? failure.fetch("id") : "preserved",
               sha256: [ruby, signature].map { Digest::SHA256.hexdigest(_1) } }
    result[:prior_index] = prior if prior
    result[:read_index] = read if read
    result[:consumer] = sink if sink
    if guard
      result[:nullable] = rhs.first.fetch(:nullable)
      result[:guard] = guard
      result[:writes_before_raise] = [prior, (i if guard == :after)].compact
    end
    if failure
      xs = failure.fetch("witness")
      result[:witness] = failure.fetch("id") == "read" ? { tuple: xs } : { value: xs.fetch(0) }
    end
    result
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/tuple_store.rb Owner#method SOURCE.rb SIGNATURE.rbs CALLER_TUPLE or (--caller | --bit-length | --consumer) Owner#method SOURCE.rb SIGNATURE.rbs" unless ARGV.size == 4
  begin
    if %w[--caller --bit-length --consumer].include?(ARGV.first)
      _, selector, ruby, sig = ARGV
      observe = { "--consumer" => :consumer, "--bit-length" => true }.fetch(ARGV.first, false)
      result = TupleStore.from_caller(selector, File.read(ruby), File.read(sig), observe:)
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
