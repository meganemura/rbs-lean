# frozen_string_literal: true

# Read an (Integer) -> Integer? method. Each early return tests the
# parameter against zero. The last expression is unconditional.
require_relative "arithmetic"

module Piecewise
  module_function

  def branch(node, amount)
    return nil if node.is_a?(Prism::NilNode)
    Arithmetic.expression(node, amount, nil)
  end

  def guard(node, amount)
    unless node.is_a?(Prism::IfNode) && !node.subsequent && node.statements.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a conditional early return"
    end
    test = node.predicate
    unless test.is_a?(Prism::CallNode) && !test.call_operator && !test.block &&
           test.receiver.is_a?(Prism::LocalVariableReadNode) && test.receiver.depth.zero? &&
           test.receiver.name == amount && %i[< <= == != >= >].include?(test.name)
      raise ArgumentError, "expected the argument compared to zero"
    end
    zero = Reader.only(test.arguments&.arguments, "comparison operand")
    raise ArgumentError, "expected literal zero" unless zero.is_a?(Prism::IntegerNode) && zero.value.zero?
    ret = Reader.only(node.statements.body, "return")
    raise ArgumentError, "expected an explicit return" unless ret.is_a?(Prism::ReturnNode)
    { test: test.name.to_s, result: branch(Reader.only(ret.arguments&.arguments, "return value"), amount) }
  end

  def parse(selector, source, signature)
    raise ArgumentError, "expected UTF-8" unless source.valid_encoding? && signature.valid_encoding?
    owner, name = Reader.selector(selector)
    klass = Reader.lookup(Reader.declarations(signature), RBS::AST::Declarations::Class, owner)
    computation = body(Arithmetic.definition(source, owner, name), klass, name)
    sha256 = { ruby: source, rbs: signature }.transform_values { Digest::SHA256.hexdigest(_1) }
    { method: selector, sha256:, computation: }
  end

  def body(method, klass, name)
    f = Reader.method_type(klass, name)
    param = Reader.only(f.required_positionals, "RBS parameter")
    integer = { required: true, nullable: false, type: ["Integer"] }
    unless Reader.domain(param.type) == integer && Reader.domain(f.return_type) == integer.merge(nullable: true)
      raise ArgumentError, "expected (Integer) -> Integer?"
    end
    arg = Reader.only(method.parameters&.compact_child_nodes, "Ruby parameter")
    unless arg.is_a?(Prism::RequiredParameterNode) && method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a required positional argument and a plain body"
    end
    nodes = method.body.body.dup
    last = branch(nodes.pop, arg.name)
    guards = nodes.map { guard(_1, arg.name) }
    { guards:, last: }
  end

  def check(selector, source, signature, proposed = nil, updated = nil)
    a = parse(selector, source, signature)
    b = proposed ? parse(selector, proposed, updated) : a
    request = { id: selector, before: a.fetch(:computation), after: b.fetch(:computation) }
    row = oracle([request], "--piecewise").first
    left = a.merge(row.fetch("before").transform_keys(&:to_sym))
    return { status: "analyzed", **left } unless proposed
    { status: row.fetch("ok") ? "equivalent" : "different", before: left,
      after: b.merge(row.fetch("after").transform_keys(&:to_sym)), check: row.except("id", "before", "after") }
  end
end

if $PROGRAM_NAME == __FILE__
  unless [3, 5].include?(ARGV.size)
    abort "Usage: ruby script/piecewise.rb Owner#method SOURCE.rb SIG.rbs [AFTER.rb AFTER.rbs]"
  end
  begin
    selector = ARGV.shift
    report = Piecewise.check(selector, *ARGV.map { File.binread(_1).force_encoding("UTF-8") })
    puts JSON.generate(report)
    exit(report.fetch(:status) == "different" ? 1 : 0)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
