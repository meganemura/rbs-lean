# frozen_string_literal: true

require_relative "arithmetic"
require_relative "generic_array"

# Check a single integer-literal store and the length facts leading to it.
module GuardedArray
  module_function

  def natural(node)
    raise ArgumentError, "expected a nonnegative integer literal" unless node.is_a?(Prism::IntegerNode) && node.value >= 0
    node.value
  end

  def local(node)
    node.name if node.is_a?(Prism::LocalVariableReadNode) && node.depth.zero?
  end

  def call?(node, name, receivers, argc)
    node.is_a?(Prism::CallNode) && node.name == name && !node.block &&
      [nil, "."].include?(node.call_operator) && receivers.include?(local(node.receiver)) &&
      (node.arguments&.arguments || []).size == argc
  end

  def guard(node, param)
    unless node.is_a?(Prism::IfNode) && !node.subsequent && node.statements.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected an early return on length"
    end
    ret = Reader.only(node.statements.body, "guard statement")
    unless ret.is_a?(Prism::ReturnNode) &&
           Reader.only(ret.arguments&.arguments, "guard return value").is_a?(Prism::IntegerNode)
      raise ArgumentError, "expected an early return of an integer literal"
    end
    test = node.predicate
    unless test.is_a?(Prism::CallNode) && test.name == :< && !test.call_operator && !test.block &&
           call?(test.receiver, :length, [param], 0)
      raise ArgumentError, "expected a direct length comparison"
    end
    natural(Reader.only(test.arguments&.arguments, "length threshold"))
  end

  def parse(selector, source, signature)
    owner, name = Reader.selector(selector)
    type = Reader.parameter(Reader.declarations(signature), owner, name).to_s
    method = Arithmetic.definition(source, owner, name)
    arg = Reader.only(method.parameters&.compact_child_nodes, "Ruby parameter")
    unless arg.is_a?(Prism::RequiredParameterNode) && method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a required positional argument and a plain body"
    end
    nodes = method.body.body.dup
    aliases = [arg.name]
    minimum = nodes.first.is_a?(Prism::IfNode) ? guard(nodes.shift, arg.name) : 0
    nodes.each do |node|
      if node.is_a?(Prism::LocalVariableWriteNode) && node.depth.zero? && aliases.include?(local(node.value))
        aliases << node.name
      elsif call?(node, :clear, aliases, 0)
        minimum = 0
      elsif call?(node, :[]=, aliases, 2) && node.attribute_write?
        index, value = node.arguments.arguments
        raise ArgumentError, "expected an integer literal value" unless value.is_a?(Prism::IntegerNode)
        return { id: selector, source: type, target: "Array[#{value.value}]", access: "guarded_assign",
                 index: natural(index), minimum: }
      else
        raise ArgumentError, "unsupported statement before indexed write"
      end
    end
    raise ArgumentError, "expected an indexed write"
  end

  def check(selector, source, signature)
    request = parse(selector, source, signature)
    GenericArray.check([request]).first.merge("minimum" => request.fetch(:minimum), "index" => request.fetch(:index))
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    raise ArgumentError, "usage: guarded_array.rb Owner#method SOURCE.rb SIG.rbs" unless ARGV.size == 3
    row = GuardedArray.check(ARGV[0], File.read(ARGV[1], encoding: "UTF-8"), File.read(ARGV[2], encoding: "UTF-8"))
    puts JSON.generate(row)
    exit(row.fetch("ok") ? 0 : 1)
  rescue ArgumentError, RBS::ParsingError, SystemCallError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
