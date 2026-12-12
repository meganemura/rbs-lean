# frozen_string_literal: true

require_relative "type_argument_line_check"
require "rbs/test"

module ExtractAssertion
  module_function

  SIGNATURE = <<~RBS
    class Tray
      def consume: (Array[String | Integer]) -> Array[String | Integer]
      def value: () -> Array[String | Integer]
    end
  RBS

  BEFORE = <<~'RUBY'
    class Tray
      def consume(value) = value
      def value
        consume(
          [1] #: Array[String | Integer]
        )
      end
    end
  RUBY

  # Replays the written source from Tydy ceeefd2 and b483f99.
  LEGACY = <<~'RUBY'
    class Tray
      def consume(value) = value
      def value
        saved = [1]
        consume(
          saved #: Array[String | Integer]
        )
      end
    end
  RUBY

  CARRIED = <<~'RUBY'
    class Tray
      def consume(value) = value
      def value
        saved = [1] #: Array[String | Integer]
        consume(
          saved
        )
      end
    end
  RUBY

  def expressions(typing)
    arrays = []
    assertions = []
    reads = []
    visit = lambda do |node|
      next unless node.is_a?(Parser::AST::Node)
      case node.type
      when :array
        raise "unexpected producer" unless node.loc.expression.source == "[1]"
        arrays << typing.type_of(node:)
      when :assertion
        operand = node.children.first
        role =
          case operand.type
          when :array then "producer"
          when :lvar then "saved" if operand.children.first == :saved
          end
        raise "unsupported assertion operand" unless role
        assertions << [role, typing.type_of(node: operand).to_s, typing.type_of(node:).to_s]
      when :lvar
        reads << typing.type_of(node:).to_s if node.children.first == :saved
      end
      node.children.each(&visit)
    end
    visit.call(typing.source.node)
    raise "expected one producer and one assertion" unless arrays.size == 1 && assertions.size == 1
    { producer: arrays.first, asserted: assertions.first, reads: }
  end

  def domain(type)
    raise "unsupported producer type" unless type.is_a?(Steep::AST::Types::Name::Instance) &&
      type.name.to_s == "::Array" && type.args.size == 1
    element = type.args.first
    branches = element.is_a?(Steep::AST::Types::Union) ? element.types : [element]
    names = branches.map do |branch|
      raise "unsupported element: #{branch}" unless branch.is_a?(Steep::AST::Types::Name::Instance) && branch.args.empty?
      { "::String" => "string", "::Integer" => "integer" }.fetch(branch.name.to_s)
    end
    names.sort
  end

  def inspect_case(text, checker)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      static = nil
      BoundCall.trace(dir, text, signature: SIGNATURE) do |typing|
        calls = typing.method_calls.values.select { _1.method_name == :consume }
        raise "expected one consuming call" unless calls.size == 1
        values = expressions(typing)
        static = values.merge(producer: values[:producer].to_s, elements: domain(values[:producer]),
                              consumer: calls.first.actual_method_type.to_s,
                              errors: TypeArgumentLineCheck.diagnostics(typing))
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Tray.new.value)\n")
      raise stderr unless status.success?
      runtime = JSON.parse(stdout)
      conforming = %w[Array[Integer] Array[String|Integer]].map do |array|
        checker.value(runtime, RBS::Parser.parse_type(array))
      end
      static.merge(tools:, runtime:, conforming:)
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env: environment)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    write = "    saved << 'tea'\n    consume("
    { before: BEFORE, legacy: LEGACY, carried: CARRIED,
      legacy_write: LEGACY.sub("    consume(", write),
      carried_write: CARRIED.sub("    consume(", write) }.transform_values { inspect_case(_1, checker) }
  end

  def lean(data)
    lines = ["import Rbs.AssertionWrite", "open Rbs.AssertionWrite"]
    data.each do |name, row|
      element =
        case row.fetch(:elements)
        when ["integer"] then ".integer"
        when ["integer", "string"] then "(.union .string .integer)"
        else raise "unsupported projected array domain"
        end
      lines << "def domain_#{name} : Rbs.Reader.Domain := ⟨false, #{element}⟩"
      lines << "def role_#{name} : String := #{row[:asserted].first.dump}"
      lines << "def consumer_#{name} : String := #{row[:consumer].dump}"
    end
    lines << <<~LEAN
      example : consumer_before = consumer_legacy ∧ consumer_before = consumer_carried := by decide
      example : role_before ≠ role_legacy ∧ role_before = role_carried := by decide
      example : domain_before = domain_carried := rfl
      example : domain_legacy = integerArray := rfl
      example : domain_legacy_write = integerArray := rfl
      example : domain_carried_write = unionArray := rfl
      example : Rbs.GenericArray.Fits domain_carried_write (Rbs.ArrayAlias.original true originalElements addedElement) :=
        accepts_append_with_assertion
      example : ¬ Rbs.GenericArray.Fits domain_legacy_write (Rbs.ArrayAlias.original true originalElements addedElement) :=
        rejects_append_without_assertion
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = ExtractAssertion.report
  puts ARGV == ["--lean"] ? ExtractAssertion.lean(data) : JSON.pretty_generate(data)
end
