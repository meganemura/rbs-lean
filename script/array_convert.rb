# frozen_string_literal: true

require_relative "bound_stages"
require "rbs/test"

module ArrayConvert
  module_function

  INPUTS = { "String" => "s", "Array[String]" => ["s"], "Array[Integer]" => [1] }.freeze
  MODES = { installed: false, earlier: true, supplied: :all }.freeze

  # Read the actual overloads. The isolated class receives a copy of
  # the first method type only. No implementation of Plain is assumed.
  def contracts
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env:)
    entry = builder.build_singleton(RBS::TypeName.parse("::Array")).methods.fetch(:try_convert)
    overloads = entry.method_types
    first = overloads.fetch(0)
    file = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("array.rbs")
    raise "different source" unless File.identical?(first.location.buffer.name, file)
    bound = first.type_params.first.upper_bound_type
    element = bound.args.first
    raise "changed dependency" unless bound.name.to_s == "::Array" && bound.args.size == 1 &&
      element.is_a?(RBS::Types::Variable) && element.name == first.type_params.fetch(1).name
    signature = <<~RBS
      class Plain
        def self.try_convert: #{first}
      end
      module ArrayConvert
        class Box
          def to_ary: () -> Array[String]
        end
      end
    RBS
    [{ core: overloads.map(&:to_s), line: first.location.start_line, signature: }, builder]
  end

  def calls
    owners = %w[Plain Array]
    explicit = owners.product(INPUTS.keys, %w[Integer String])
    normal = owners.product(INPUTS.keys + ["Box"])
    (explicit + normal).map.with_index(1) do |(owner, arg, u), line|
      value = arg == "Box" ? "ArrayConvert::Box.new" : INPUTS.fetch(arg).inspect
      source = "#{owner}.try_convert(#{value})"
      source += " # $ #{arg}, #{u}" if u
      { line:, owner:, arg:, u:, source: }
    end
  end

  def text
    calls.map { _1[:source] }.join("\n") + "\n"
  end

  def worker(mode)
    require "steep"
    table, = contracts
    Dir.mktmpdir do |dir|
      types = errors = trace = nil
      checks = BoundStages.comparisons(MODES.fetch(mode)) do
        trace = BoundCall.trace(dir, text, signature: table[:signature]) do |typing|
          errors = typing.errors.map do |d|
            loc = d.location
            [loc.respond_to?(:start_line) ? loc.start_line : loc.line, d.diagnostic_code]
          end.sort
          types = typing.source.node.children.map do |node|
            send = node.type == :tapp ? node.children.first : node
            call = typing.call_of(node: send)
            decls = call.method_decls.to_a
            raise "ambiguous declaration" unless decls.size == 1
            decl = decls.first
            { owner: decl.method_name.to_s, declaration: decl.method_type.to_s,
              selected: call.respond_to?(:actual_method_type) ? call.actual_method_type.to_s : nil,
              result: typing.type_of(node: node).to_s }
          end
        end
      end
      { checks:, trace:, errors:, types: }
    end
  end

  class Box
    attr_reader :array, :count

    def initialize
      @array = ["s"]
      @count = 0
    end

    def to_ary
      @count += 1
      array
    end
  end

  def observe(builder)
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    calls.select { _1[:owner] == "Array" }.map do |row|
      arg, u = row.values_at(:arg, :u)
      input = arg == "Box" ? Box.new : INPUTS.fetch(arg).dup
      value = Array.try_convert(input)
      outcome = { line: row[:line], value:, same: input.equal?(value) }
      if u
        outcome[:source] = checker.value(input, RBS::Parser.parse_type(arg))
        outcome[:upper] = checker.value(input, RBS::Parser.parse_type("Array[#{u}]"))
      elsif arg == "Box"
        outcome.merge!(calls: input.count, same_conversion: input.array.equal?(value))
      end
      outcome
    end
  end

  def reports
    table, builder = contracts
    workers = MODES.keys.to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise err unless status.success?
      [mode, JSON.parse(out)]
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      File.write("#{dir}/sig/probe.rbs", table[:signature])
      File.write("#{dir}/Steepfile", BoundCall::CONFIG)
      File.write("#{dir}/probe.rb", text)
      tools = [:steep, :scarp].to_h do |checker|
        [checker, { default: BoundCall.diagnostics(dir, checker, false),
                    hints: BoundCall.diagnostics(dir, checker, true) }]
      end
      { table:, calls:, workers:, tools:, observed: observe(builder) }
    end
  end

  def shape(name)
    case name.delete(":")
    when "String" then "(.scalar ⟨false, .string⟩)"
    when "Array[String]" then "(.array ⟨false, .string⟩)"
    when "Array[Integer]" then "(.array ⟨false, .integer⟩)"
    else raise "unsupported argument"
    end
  end

  def lean(data)
    lines = ["import Rbs.ArrayConvert", "open Rbs.ArrayConvert"]
    data[:workers].each_value do |report|
      report.fetch("checks").each_value do |checks|
        raise "expected one bound" unless checks.size == 1
        observed = checks.first
        sub, sup = observed.fetch("operands")
        elem = /\A::Array\[(U|::Integer|::String)\]\z/.match(sup) or raise "unsupported upper bound"
        bound = elem[1] == "U" ? "none" : "(some #{BoundStages.domain(elem[1])})"
        lines << "example : check #{shape(sub)} #{bound} = #{observed.fetch('accepted')} := by decide +kernel"
      end
    end
    data[:observed].each do |entry|
      next unless entry.key?(:upper)
      row = data[:calls].fetch(entry.fetch(:line) - 1)
      arg, u = shape(row.fetch(:arg)), BoundStages.domain(row.fetch(:u))
      lines << "example : check #{arg} (some #{u}) = #{entry[:upper]} := by decide +kernel"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(ArrayConvert.worker(ARGV.fetch(1).to_sym))
  else
    data = ArrayConvert.reports
    puts ARGV == ["--lean"] ? ArrayConvert.lean(data) : JSON.pretty_generate(data)
  end
end
