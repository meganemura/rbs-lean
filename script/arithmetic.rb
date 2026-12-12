# frozen_string_literal: true

# Parse two small integer methods and send their bodies to the Lean checker.
# No application code is executed. The external RBS is the type contract.
require_relative "call_shape"
require "prism"

module Arithmetic
  module_function

  def classes(text, hierarchy: false)
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid Ruby" unless parsed.success? && !parsed.data_loc
    classes = parsed.value.statements.body
    flat = classes.all? do |node|
      node.is_a?(Prism::ClassNode) && node.constant_path.is_a?(Prism::ConstantReadNode) &&
        node.constant_path.name != :Integer &&
        (!node.superclass || (hierarchy && node.superclass.is_a?(Prism::ConstantReadNode))) &&
        ((hierarchy && node.superclass && !node.body) ||
         (node.body.is_a?(Prism::StatementsNode) && node.body.body.all? { _1.is_a?(Prism::DefNode) && !_1.receiver }))
    end
    raise ArgumentError, "expected flat classes containing ordinary instance methods" unless flat
    classes
  end

  def definition(text, owner_name, method_name)
    owner = Reader.only(classes(text).select { _1.constant_path.name.to_s == owner_name }, "class #{owner_name}")
    Reader.only(owner.body.body.select { _1.name.to_s == method_name }, "method #{method_name}")
  end

  def expression(node, amount, keyword, local = nil)
    case node
    when Prism::IntegerNode
      node.value
    when Prism::LocalVariableReadNode
      raise ArgumentError, "expected a direct read" unless node.depth.zero?
      return "local" if node.name == local
      raise ArgumentError, "expected the amount or saved integer" unless node.name == amount
      "amount"
    when Prism::ParenthesesNode
      raise ArgumentError, "expected parentheses around an expression" unless node.body.is_a?(Prism::StatementsNode)
      expression(Reader.only(node.body.body, "expression"), amount, keyword, local)
    when Prism::OrNode
      unless node.left.is_a?(Prism::LocalVariableReadNode) && node.left.depth.zero? && node.left.name == keyword &&
             node.right.is_a?(Prism::IntegerNode) && node.operator == "||"
        raise ArgumentError, "expected a literal fallback for the keyword"
      end
      { or: node.right.value }
    when Prism::CallNode
      unless node.name == :+ && node.receiver && !node.call_operator && !node.block
        raise ArgumentError, "expected infix integer addition"
      end
      rhs = Reader.only(node.arguments&.arguments, "right operand")
      ["+", expression(node.receiver, amount, keyword, local), expression(rhs, amount, keyword, local)]
    else
      raise ArgumentError, "unsupported arithmetic expression"
    end
  end

  def parse(selector, source, signature)
    raise ArgumentError, "expected UTF-8" unless source.valid_encoding?
    contract, = CallShape.parse(signature, selector)
    integer = { required: true, nullable: false, type: ["Integer"] }
    unless contract.fetch(:positional) == integer && contract.fetch(:result) == integer &&
           contract.fetch(:keyword) == integer.merge(required: false, nullable: true)
      raise ArgumentError, "expected one Integer input, optional nullable Integer keyword and Integer result"
    end
    method = definition(source, *Reader.selector(selector))
    params = method.parameters&.compact_child_nodes
    unless params&.size == 2 && params.first.is_a?(Prism::RequiredParameterNode) &&
           params.last.is_a?(Prism::OptionalKeywordParameterNode) &&
           params.first.name != params.last.name && params.last.name.to_s == contract.fetch(:name) &&
           method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "Ruby and RBS parameter layouts disagree or body is not a plain expression"
    end
    default = params.last.value
    unless default.is_a?(Prism::NilNode) || default.is_a?(Prism::IntegerNode)
      raise ArgumentError, "expected a literal nil or integer default"
    end
    nodes = method.body.body
    computation = { default: default.is_a?(Prism::IntegerNode) ? default.value : nil }
    local = nil
    if nodes.size == 2
      assignment = nodes.first
      unless assignment.is_a?(Prism::LocalVariableWriteNode) && assignment.depth.zero? &&
             params.none? { _1.name == assignment.name }
        raise ArgumentError, "expected one fresh local"
      end
      # Resolve initializer reads without the new binding in scope.
      computation[:let] = expression(assignment.value, params.first.name, params.last.name)
      local = assignment.name
    elsif nodes.size != 1
      raise ArgumentError, "expected one result expression and at most one binding"
    end
    computation[:body] = expression(nodes.last, params.first.name, params.last.name, local)
    hash = { ruby: source, rbs: signature }.transform_values { Digest::SHA256.hexdigest(_1) }
    { method: selector, sha256: hash, name: contract.fetch(:name), computation: }
  end

  def compare(before, after)
    a, b = [before, after].map { parse(*_1) }
    raise ArgumentError, "keyword labels differ" unless a.fetch(:name) == b.fetch(:name)
    request = { id: "compute", name: a.fetch(:name), before: a.fetch(:computation), after: b.fetch(:computation) }
    row = oracle([request], "--arithmetic").first
    { status: row.fetch("ok") ? "equivalent" : "different", scope: "integer_result",
      before: a, after: b, check: row.except("id") }
  end
end

if $PROGRAM_NAME == __FILE__
  unless [4, 6].include?(ARGV.size)
    abort "Usage: ruby script/arithmetic.rb FIRST#method SECOND#method SOURCE.rb SIG.rbs [AFTER.rb AFTER.rbs]"
  end
  begin
    first, second, *paths = ARGV
    files = paths.map { File.binread(_1).force_encoding("UTF-8") }
    report = Arithmetic.compare([first, *files.first(2)], [second, *files.last(2)])
    puts JSON.generate(report)
    exit(report.fetch(:check).fetch("ok") ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
