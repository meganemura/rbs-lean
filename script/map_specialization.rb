# frozen_string_literal: true

require_relative "type_argument_edit"
require "rbs/test"

module MapSpecialization
  module_function

  MAP_DECLARATION = "[T] () { (E item) -> T } -> ::Array[T]"
  CALL_ID = "buffer_lines_map"
  CONTENTS = ["", "🍵\nrbs\n", "tea"].freeze

  # This projection accepts resolved class applications with at most
  # one argument. Additional method or type shapes require a new model.
  def project(type)
    raise "unsupported instance type: #{type}" unless type.is_a?(RBS::Types::ClassInstance) ||
      type.is_a?(Steep::AST::Types::Name::Instance)
    raise "unsupported type arity: #{type}" if type.args.size > 1
    name = type.name.absolute!.to_s
    [name, type.args.first && project(type.args.first)]
  end

  def receiver_type(signature)
    declaration = signature.lines.find { _1.match?(/^  def ranges: /) }
    result = RBS::Parser.parse_method_type(declaration.delete_prefix("  def ranges: ")).type.return_type
    unless result.is_a?(RBS::Types::ClassInstance) && result.name.absolute!.to_s == "::Array" && result.args.size == 1
      raise "unsupported ranges: #{result}"
    end
    result
  end

  def selected_call(typing, coordinate)
    calls = typing.method_calls.select { |_, call| call.method_name == :map }
    raise "expected exactly one map call" unless calls.size == 1
    send, call = calls.first
    raise "wrong map selector" unless TypeArgumentPairs.selector(send) == coordinate
    declarations = call.method_decls.map(&:method_type)
    core = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("array.rbs")
    raise "different map declaration" unless declarations.size == 1 && declarations.first.to_s == MAP_DECLARATION &&
      File.identical?(declarations.first.location.buffer.name, core)
    [send, call]
  end

  def selected(typing, coordinate)
    send, call = selected_call(typing, coordinate)
    applied = call.actual_method_type
    block = applied.block
    params = block.type.params
    unless applied.type_params.empty? && block.required? && params.required.size == 1 &&
      params.optional.empty? && params.rest.nil? && params.required_keywords.empty? &&
      params.optional_keywords.empty? && params.rest_keywords.nil?
      raise "unsupported instantiated block: #{applied}"
    end
    expression = typing.type_of(node: send)
    raise "different call expression result" unless applied.type.return_type == expression
    [project(params.required.first), project(block.type.return_type), project(expression)]
  end

  def inspect_call(source, signature, factory, checker)
    coordinate = TypeArgumentEdit.select_range_call(source).fetch(:coordinate)
    expected = receiver_type(signature)
    ranges_fit = CONTENTS.map do |content|
      buffer = RBS::Buffer.new(name: Pathname("probe"), content:)
      checker.value(buffer.ranges, expected)
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), source)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      contract = nil
      observed = TypeArgumentPairs.observe(dir, source, signature, factory, ids: { coordinate => CALL_ID }) do |typing|
        contract = selected(typing, coordinate)
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      { observed:, receiver: project(expected.args.first), contract:, tools:,
        runtime: TypeArgumentOwner.runtime(source), ranges_fit: }
    end
  end

  def report
    sources, signature = TypeArgumentOwner.versions
    # Check the client in isolation. The RBS signature supplies the
    # dependency, while the runtime probe uses the original RBS::Buffer.
    source = sources.fetch(:original).sub("  def ranges = [0...3]\n", "")
    invalid = signature.sub("Array[Range[Integer]]", "Array[Integer]")
    narrow = source.sub("self.content[_1] || raise", "_1.begin.to_s")
    raise "changed installed source" if source == sources.fetch(:original) || narrow == source || invalid == signature
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env: environment)
    factory = Steep::AST::Types::Factory.new(builder:)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    { original: [source, signature], changed: [source, invalid],
      narrow: [narrow, signature], narrow_changed: [narrow, invalid] }.transform_values do |text, rbs|
      inspect_call(text, rbs, factory, checker)
    end
  end

  def type_expr(pair)
    name, argument = pair
    argument ? "(.generic #{name.dump} #{type_expr(argument)})" : "(.named #{name.dump})"
  end

  def lean(data)
    lines = ["import Rbs.MapSpecialization", "import Rbs.TypeArgumentPairs",
             "open Rbs.MapSpecialization Rbs.TypeArgumentPairs"]
    data.each do |name, row|
      sites = row.fetch(:observed).fetch(:sites)
      pairs = sites.map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      explicit = sites.fetch(0).fetch(:expanded).fetch(0)
      contract = row.fetch(:contract).map { type_expr(_1) }.join(", ")
      receiver = type_expr(row.fetch(:receiver))
      lines << "def args_#{name} : Entries := [#{pairs.join(', ')}]"
      lines << "def observed_#{name} : Contract := ⟨#{contract}⟩"
      lines << "example : specialize #{receiver} (.named #{explicit.dump}) = observed_#{name} := by decide"
    end
    lines << <<~LEAN
      example : compare args_original args_changed = .preserved := by decide
      example : compare args_narrow args_narrow_changed = .preserved := by decide
      example : observed_original.result = observed_changed.result := by decide
      example : observed_original.blockArgument ≠ observed_changed.blockArgument := by decide
      example : observed_narrow.result = observed_narrow_changed.result := by decide
      example : observed_narrow.blockArgument ≠ observed_narrow_changed.blockArgument := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = MapSpecialization.report
  puts ARGV == ["--lean"] ? MapSpecialization.lean(data) : JSON.pretty_generate(data)
end
