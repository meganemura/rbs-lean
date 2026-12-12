# frozen_string_literal: true

# Inspect one declared method body. Never load the supplied Ruby file.
require "prism"
require_relative "method"
require_relative "tuples"

module TupleStore
  module_function

  def extract(text, owner, name)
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
    array, value = params.requireds.map(&:name)
    call = Reader.only(method.body.body, "assignment")
    unless array != value && call.is_a?(Prism::CallNode) && call.name == :[]= && !call.block &&
           !call.call_operator_loc && call.receiver.is_a?(Prism::LocalVariableReadNode) &&
           call.receiver.name == array && call.arguments&.arguments&.size == 2
      raise ArgumentError, "expected an indexed assignment to the first parameter"
    end
    index, rhs = call.arguments.arguments
    unless index.is_a?(Prism::IntegerNode) && index.value >= 0 &&
           rhs.is_a?(Prism::LocalVariableReadNode) && rhs.name == value
      raise ArgumentError, "expected a nonnegative literal index and the second parameter"
    end
    index.value
  end

  def check(selector, ruby, signature, source)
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
    a = Tuples.encode(Scalars.parse(source))
    b = Tuples.encode(array)
    raise ArgumentError, "index outside the fixed tuple" unless i < a.size && i < b.size
    rhs = [Reader.domain(value)]
    inputs = { read: [a, b], declared_write: [rhs, [b.fetch(i)]], caller_write: [rhs, [a.fetch(i)]] }
    rows = oracle(inputs.map { |id, (s, t)| { id: id.to_s, source: s, target: t, access: "read" } }, "--tuple")
    failure = rows.find { !_1.fetch("ok") }
    result = { method: selector, index: i, status: failure ? failure.fetch("id") : "preserved",
               sha256: [ruby, signature].map { Digest::SHA256.hexdigest(_1) } }
    if failure
      xs = failure.fetch("witness")
      result[:witness] = failure.fetch("id") == "read" ? { tuple: xs } : { value: xs.fetch(0) }
    end
    result
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/tuple_store.rb Owner#method SOURCE.rb SIGNATURE.rbs CALLER_TUPLE" unless ARGV.size == 4
  begin
    selector, ruby, sig, caller_type = ARGV
    result = TupleStore.check(selector, File.read(ruby), File.read(sig), caller_type)
    puts JSON.generate(result)
    exit(result[:status] == "preserved" ? 0 : 1)
  rescue SystemCallError, ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
