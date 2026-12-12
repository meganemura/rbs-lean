# frozen_string_literal: true

require_relative "map_specialization"

module IndexOverload
  module_function

  DECLARATIONS = {
    "(::int start, ?::int length) -> ::String?" => :index,
    "(::range[::int?] range) -> ::String?" => :range,
    "(::Regexp regexp, ?::MatchData::capture backref) -> ::String?" => :regexp,
    "(::String substring) -> ::String?" => :substring
  }.freeze

  def fixtures
    sources, signature = TypeArgumentOwner.versions
    source = sources.fetch(:original).sub("  def ranges = [0...3]\n", "")
    { range: signature, index: signature.sub("Array[Range[Integer]]", "Array[Integer]"),
      mixed: signature.sub("Array[Range[Integer]]", "Array[Range[Integer] | Integer]") }
      .transform_values { [source, _1] }
  end

  def selector(text)
    node = Prism.parse(text).value.breadth_first_search do |candidate|
      candidate.is_a?(Prism::CallNode) && candidate.name == :[] &&
        candidate.receiver.is_a?(Prism::CallNode) && candidate.receiver.name == :content
    end
    location = node.message_loc
    [location.start_line, location.start_character_column]
  end

  def kinds(type)
    if type.is_a?(RBS::Types::Union) || type.is_a?(Steep::AST::Types::Union)
      return type.types.flat_map { kinds(_1) }
    end

    projected = MapSpecialization.project(type)
    [{ ["::Integer", nil] => :index, ["::Range", ["::Integer", nil]] => :range }.fetch(projected)]
  end

  def index_call(typing, coordinate)
    calls = typing.method_calls.select { |_, call| call.method_name == :[] }
    raise "expected exactly one indexing call" unless calls.size == 1
    node, call = calls.first
    raise "different String selector" unless TypeArgumentPairs.selector(node) == coordinate &&
      call.receiver_type.to_s == "::String" && node.children.size == 3
    core = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("string.rbs")
    clauses = call.method_decls.map do |definition|
      decl = definition.method_type
      raise "missing core signature" unless File.identical?(decl.location.buffer.name, core)
      { kind: DECLARATIONS.fetch(decl.to_s), line: decl.location.start_line }
    end.sort_by { _1[:line] }
    selected =
      case call
      when Steep::TypeInference::MethodCall::Typed
        raise "ambiguous chosen declaration" unless clauses.size == 1
        chosen = clauses.first.fetch(:kind)
        raise "different result" unless call.actual_method_type.type.return_type.to_s == "(::String | nil)"
        chosen
      when Steep::TypeInference::MethodCall::Error then nil
      else raise "unsupported indexing result: #{call.class}"
      end
    argument = node.children.fetch(2)
    expression = typing.type_of(node: node)
    raise "different indexing result" unless expression == call.return_type
    { input: kinds(typing.type_of(node: argument)), selected:, clauses:, expression: expression.to_s }
  end

  def inspect_case(text, signature, checker)
    coordinate = TypeArgumentEdit.select_range_call(text).fetch(:coordinate)
    index = selector(text)
    expected = MapSpecialization.receiver_type(signature)
    ranges_fit = MapSpecialization::CONTENTS.map do |content|
      buffer = RBS::Buffer.new(name: Pathname("probe"), content:)
      checker.value(buffer.ranges, expected)
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      row = nil
      pairs, = TypeArgumentPairs.trace_sites(dir, text, signature, ids: { coordinate => MapSpecialization::CALL_ID }) do |typing|
        map, call = MapSpecialization.selected_call(typing, coordinate)
        row = index_call(typing, index).merge(map_result: typing.type_of(node: map).to_s,
          map_input: kinds(call.actual_method_type.block.type.params.required.fetch(0)))
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      row.merge(pairs:, declared: kinds(expected.args.first), tools:, ranges_fit:,
                runtime: TypeArgumentOwner.runtime(text))
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env: environment)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    cases = fixtures.transform_values { |text, signature| inspect_case(text, signature, checker) }
    witness = ["tea"[0], "tea"[0...2]]
    result_type = RBS::Parser.parse_type("String?")
    { cases:, witness:, fits: witness.map { checker.value(_1, result_type) } }
  end

  def lean(data)
    lines = ["import Rbs.IndexOverload", "import Rbs.TypeArgumentPairs",
             "open Rbs.IndexOverload Rbs.TypeArgumentPairs"]
    data.fetch(:cases).each do |name, row|
      pairs = row[:pairs][:sites].map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      input = "[#{row[:input].map { ".#{_1}" }.join(', ')}]"
      selected = row[:selected] ? "some .#{row[:selected]}" : "none"
      result = { "(::String | nil)" => ".stringOrNil", "untyped" => ".untyped" }.fetch(row[:expression])
      lines << "def args_#{name} : Entries := [#{pairs.join(', ')}]"
      lines << "def input_#{name} : List Kind := #{input}"
      lines << "def chosen_#{name} : Option Kind := #{selected}"
      lines << "def result_#{name} : Rbs.IndexOverload.Result := #{result}"
      lines << "example : select input_#{name} = chosen_#{name} := by decide"
      lines << "example : result chosen_#{name} = result_#{name} := by decide"
    end
    lines << <<~LEAN
      example : compare args_range args_index = .preserved := by decide
      example : compare args_range args_mixed = .preserved := by decide
      example : chosen_range ≠ chosen_index ∧ result_range = result_index := by decide
      example : chosen_mixed = none ∧ result_mixed = .untyped := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = IndexOverload.report
  puts ARGV == ["--lean"] ? IndexOverload.lean(data) : JSON.pretty_generate(data)
end
