# frozen_string_literal: true

require_relative "explicit_context"

module NestedContext
  module_function

  SIGNATURE = <<~RBS
    class Tray
      def id: [A] (A) -> A
      def wrap: [B] (B) -> B
      def consume: (Array[String]) -> Array[String]
      def value: () -> Array[String]
    end
  RBS

  SOURCE = <<~'RUBY'
    class Tray
      def id(value) = value
      def wrap(value) = value
      def consume(value) = value
      def value
        consume(
          id(OUTER
            wrap(ARRAY)INNER
          )
        )
      end
    end
  RUBY

  def fixtures
    string = " #$ Array[String]"
    integer = " #$ Array[Integer]"
    {
      bare: ["", "", "[]"], outer: ["", string, "[]"],
      inner: [string, "", "[]"], both: [string, string, "[]"],
      conflict: [integer, string, "[]"], nonempty: ["", "", '["tea"]']
    }.transform_values do |inner, outer, literal|
      SOURCE.sub("INNER", inner).sub("OUTER", outer).sub("ARRAY", literal)
    end
  end

  def roles(text)
    tree = Prism.parse(text).value
    { id: "outer", wrap: "inner" }.to_h do |method, role|
      node = tree.breadth_first_search { _1.is_a?(Prism::CallNode) && _1.name == method }
      loc = node.message_loc
      [[loc.start_line, loc.start_character_column], role]
    end
  end

  def selected(typing)
    %i[id wrap consume].to_h do |name|
      reads = typing.method_calls.values.select { _1.method_name == name }
      raise "expected a unique call to #{name}" unless reads.size == 1
      call = reads.first
      shape =
        case call
        when Steep::TypeInference::MethodCall::Typed then call.actual_method_type.to_s
        when Steep::TypeInference::MethodCall::Error then nil
        else raise "unsupported checker result: #{call.class}"
        end
      [name, shape]
    end
  end

  def inspect_case(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      facts = nil
      pairs, = TypeArgumentPairs.trace_sites(dir, text, SIGNATURE, ids: roles(text)) do |typing|
        facts = { element: ExtractContext.array_type(typing), selected: selected(typing),
                  errors: TypeArgumentLineCheck.diagnostics(typing) }
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Tray.new.value)\n")
      raise stderr unless status.success?
      facts.merge(pairs:, tools:, runtime: JSON.parse(stdout))
    end
  end

  def report
    fixtures.transform_values { inspect_case(_1) }
  end

  def selected_element(contract)
    return "none" unless contract
    element = contract.match(/\A\(::Array\[(::String|::Integer|untyped)\]\) -> ::Array\[\1\]\z/)&.captures&.first
    { "::String" => "some (.known .string)", "::Integer" => "some (.known .integer)",
      "untyped" => "some .unknown" }.fetch(element)
  end

  def explicit_element(vector)
    return "none" unless vector
    element = { ["::Array[::String]"] => "string", ["::Array[::Integer]"] => "integer" }.fetch(vector)
    "some .#{element}"
  end

  def lean(data)
    lines = ["import Rbs.NestedContext", "import Rbs.TypeArgumentPairs",
             "open Rbs.NestedContext Rbs.TypeArgumentPairs"]
    data.each do |name, row|
      sites = row[:pairs][:sites]
      pairs = sites.map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      outer = sites.find { _1[:site] == "outer" }
      element = { "String" => ".known .string", "Integer" => ".known .integer", nil => ".unknown" }.fetch(row[:element])
      inner = selected_element(row[:selected][:wrap])
      result = selected_element(row[:selected][:id])
      lines << "def args_#{name} : Entries := [#{pairs.join(', ')}]"
      lines << "def literal_#{name} : Element := #{element}"
      lines << "def selected_#{name} : Option Element := #{result}"
      lines << "example : some literal_#{name} = #{inner} := by decide"
      lines << "example : selectOuter (#{explicit_element(outer&.fetch(:expanded))}) literal_#{name} = selected_#{name} := by decide"
    end
    lines << <<~LEAN
      example : compare args_outer args_both = .different "inner" none (some ["::Array[::String]"]) := by decide
      example : selected_outer = selected_both := by decide
      example : literal_outer ≠ literal_both := by decide
      example : selected_conflict = none := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = NestedContext.report
  puts ARGV == ["--lean"] ? NestedContext.lean(data) : JSON.pretty_generate(data)
end
