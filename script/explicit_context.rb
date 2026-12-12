# frozen_string_literal: true

require_relative "extract_context"
require_relative "type_argument_pairs"

module ExplicitContext
  module_function

  SOURCE = <<~'RUBY'
    class Tray
      def id(value) = value
      def consume(value) = value
      def value
        consume(
          id([])COMMENT
        )
      end
    end
  RUBY

  def fixtures
    # The before and after forms come from Tydy e45893a.
    annotations = { bare: "", string: " #$ Array[String]", integer: " #$ Array[Integer]" }
    rows = annotations.transform_values do |annotation|
      call = "id([])#{annotation}"
      before = SOURCE.sub("id([])COMMENT", call)
      after = before.sub("    consume(\n      #{call}", "    saved = #{call}\n    consume(\n      saved")
      { before:, after: }
    end
    rows[:string][:detached] = rows[:bare][:after]
    rows
  end

  def selector(text)
    tree = Prism.parse(text).value
    send = tree.breadth_first_search { _1.is_a?(Prism::CallNode) && _1.name == :id }
    loc = send.message_loc
    [loc.start_line, loc.start_character_column]
  end

  def selected_id(typing, coordinate)
    calls = typing.method_calls.select { |_, call| call.method_name == :id }
    raise "expected one id call" unless calls.size == 1
    send, call = calls.first
    declaration = call.method_decls.map { _1.method_type.to_s }
    raise "unexpected id call" unless TypeArgumentPairs.selector(send) == coordinate &&
      declaration == ["[A] (A) -> A"]
    method = call.actual_method_type
    params = method.type.params
    raise "unexpected id shape" unless method.type_params.empty? && !method.block && params.required.size == 1
    [params.required.first.to_s, method.type.return_type.to_s]
  end

  def inspect_case(text, checker)
    signature = ExtractContext::SIGNATURE
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      coordinate = selector(text)
      observed = nil
      pairs, = TypeArgumentPairs.trace_sites(dir, text, signature, ids: { coordinate => "id_value" }) do |typing|
        observed = { selected: selected_id(typing, coordinate), element: ExtractContext.array_type(typing),
                     diagnostics: TypeArgumentLineCheck.diagnostics(typing) }
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Tray.new.value)\n")
      raise stderr unless status.success?
      value = JSON.parse(stdout)
      fits = %w[Array[String] Array[Integer]].map { checker.value(value, RBS::Parser.parse_type(_1)) }
      observed.merge(pairs:, tools:, runtime: value, fits:)
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env: environment)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    fixtures.transform_values { _1.transform_values { |source| inspect_case(source, checker) } }
  end

  def expr(type)
    return "none" if type.nil? || type == "::Array[untyped]"
    name = type.match(/\A::Array\[(::String|::Integer)\]\z/)&.captures&.first
    raise "unsupported observed Array type: #{type}" unless name
    "some (.generic \"::Array\" (.named #{name.dump}))"
  end

  def lean(data)
    lines = ["import Rbs.IdContext", "import Rbs.TypeArgumentPairs", "import Rbs.EmptyContext",
             "open Rbs.IdContext Rbs.TypeArgumentPairs"]
    data.each do |name, rows|
      rows.each do |variant, row|
        label = "#{name}_#{variant}"
        sites = row[:pairs][:sites]
        entries = sites.map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
        argument = sites.first&.fetch(:expanded)&.first
        input, result = row.fetch(:selected)
        lines << "def args_#{label} : Entries := [#{entries.join(', ')}]"
        lines << "def array_#{label} : Option Rbs.MapSpecialization.TypeExpr := #{expr(row[:element] && "::Array[::#{row[:element]}]")}"
        lines << "def annotation_#{label} : Option Rbs.MapSpecialization.TypeExpr := #{expr(argument)}"
        lines << "example : project annotation_#{label} = " \
          "(do let argument ← #{expr(input)}; let result ← #{expr(result)}; return ⟨argument, result⟩) := by decide"
        lines << "example : annotation_#{label} = array_#{label} := by decide"
      end
      lines << "example : compare args_#{name}_before args_#{name}_after = .preserved := by decide"
    end
    lines << <<~LEAN
      example : compare args_string_after args_string_detached =
          .different "id_value" (some ["::Array[::String]"]) none := by decide
      example : array_string_after ≠ array_string_detached := by decide
      example : Rbs.GenericArray.Fits Rbs.EmptyContext.strings [] ∧ Rbs.GenericArray.Fits Rbs.EmptyContext.integers [] :=
        Rbs.EmptyContext.same_empty_observation
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = ExplicitContext.report
  puts ARGV == ["--lean"] ? ExplicitContext.lean(data) : JSON.pretty_generate(data)
end
