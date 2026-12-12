# frozen_string_literal: true

require_relative "type_argument_line_check"
require "rbs/test"

module ExtractContext
  module_function

  SIGNATURE = <<~RBS
    class Tray
      def id: [A] (A) -> A
      def consume: (Array[String]) -> Array[String]
      def value: () -> Array[String]
    end
  RBS

  SOURCE = <<~'RUBY'
    class Tray
      def id(value) = value
      def consume(value) = value
      def value
        consume(FORM)
      end
    end
  RUBY

  # Candidate assignment and read emitted by Tydy 91682e1.
  FORMS = { empty: "[]", nested: "id([])", nonempty: '["tea"]' }.freeze

  def fixtures
    FORMS.transform_values do |form|
      original = SOURCE.sub("FORM", form)
      candidate = original.sub("    consume(#{form})", "    saved = #{form}\n    consume(saved)")
      [original, candidate]
    end
  end

  def array_type(typing)
    arrays = []
    visit = lambda do |node|
      next unless node.is_a?(Parser::AST::Node)
      arrays << typing.type_of(node:) if node.type == :array
      node.children.each(&visit)
    end
    visit.call(typing.source.node)
    type = arrays.fetch(0)
    raise "unexpected array fixture" unless arrays.size == 1 && type.is_a?(Steep::AST::Types::Name::Instance) &&
      type.name.to_s == "::Array" && type.args.size == 1
    element = type.args.first
    case element
    when Steep::AST::Types::Any then nil
    when Steep::AST::Types::Name::Instance
      raise "unsupported element type" unless element.args.empty?
      { "::String" => "String", "::Integer" => "Integer" }.fetch(element.name.to_s)
    else raise "unsupported element type"
    end
  end

  def inspect_case(text, checker)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      facts = nil
      BoundCall.trace(dir, text, signature: SIGNATURE) do |typing|
        methods = typing.method_calls.values.filter_map do |call|
          [call.method_name.to_s, call.actual_method_type.to_s] if %i[id consume].include?(call.method_name)
        end
        facts = { element: array_type(typing), methods:, errors: TypeArgumentLineCheck.diagnostics(typing) }
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Tray.new.value)\n")
      raise stderr unless status.success?
      runtime = JSON.parse(stdout)
      fits = %w[Array[String] Array[Integer]].map { checker.value(runtime, RBS::Parser.parse_type(_1)) }
      facts.merge(tools:, runtime:, fits:)
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env: environment)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    fixtures.transform_values do |before, candidate|
      { before: inspect_case(before, checker), candidate: inspect_case(candidate, checker) }
    end
  end

  def lean(data)
    lines = ["import Rbs.EmptyContext", "open Rbs.EmptyContext"]
    data.each do |name, rows|
      rows.each do |variant, row|
        label = "#{name}_#{variant}"
        domain = row[:element] ? "some strings" : "none"
        consumer = row[:methods].assoc("consume").fetch(1)
        lines << "def element_#{label} : Option Rbs.Reader.Domain := #{domain}"
        lines << "def consumer_#{label} : String := #{consumer.dump}"
        lines << "def diagnostics_#{label} : List String := #{row[:errors].map(&:last).inspect}"
      end
      lines << "example : consumer_#{name}_before = consumer_#{name}_candidate := by decide"
    end
    lines << <<~LEAN
      example : element_empty_before = some strings := rfl
      example : element_empty_candidate = none := rfl
      example : diagnostics_empty_before ≠ diagnostics_empty_candidate := by decide
      example : element_nested_before = none ∧ element_nested_candidate = none := by exact ⟨rfl, rfl⟩
      example : diagnostics_nested_before = diagnostics_nested_candidate := by decide
      example : element_nonempty_before = some strings ∧ element_nonempty_candidate = some strings :=
        ⟨rfl, rfl⟩
      example : Rbs.GenericArray.Fits strings [] ∧ Rbs.GenericArray.Fits integers [] := same_empty_observation
      example : Rbs.GenericArray.Fits strings sample ∧ ¬ Rbs.GenericArray.Fits integers sample := distinct_write_domains
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = ExtractContext.report
  puts ARGV == ["--lean"] ? ExtractContext.lean(data) : JSON.pretty_generate(data)
end
