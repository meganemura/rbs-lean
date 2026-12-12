# frozen_string_literal: true

require_relative "array_convert"
require_relative "generic_array"

module ArrayAlias
  module_function

  COMMENTS = {
    inferred: "",
    matching: " # $ Array[Integer], Integer",
    wider: " # $ Array[Integer | String], Integer | String"
  }.freeze

  INT = "Array[Integer]"
  WIDE = "Array[Integer | String]"

  def decisions
    @decisions ||= GenericArray.check([
      { id: "int", source: INT, target: INT, access: "append" },
      { id: "wide", source: INT, target: WIDE, access: "append" },
      { id: "int-copy", source: INT, target: INT, access: "read" },
      { id: "wide-copy", source: INT, target: WIDE, access: "read" }
    ]).to_h { |d| [d.fetch("id"), d] }
  end

  def cases
    # Reuse the failed append's witness on a nonempty array. A separate
    # Lean theorem shows this value invalidates every original snapshot.
    witness = decisions.fetch("wide").fetch("witness").fetch("value")
    raise "unexpected witness" unless witness == ""
    COMMENTS.keys.product([true, false], [2, witness]).map.with_index do |(mode, shared, value), i|
      source = <<~CLIENT
        xs#{i} = [1]
        ys#{i} = Array.try_convert(xs#{i})#{COMMENTS.fetch(mode)}
        target#{i} = ys#{i}#{shared ? "" : ".dup"}
        target#{i} << #{value.inspect}
        xs#{i}.fetch(-1).bit_length
      CLIENT
      { i:, line: 5 * i + 1, mode:, shared:, value:, source: }
    end
  end

  def text
    cases.map { _1[:source] }.join
  end

  def worker(mode)
    require "steep"
    Dir.mktmpdir do |dir|
      types = errors = selected = nil
      checks = BoundStages.comparisons(ArrayConvert::MODES.fetch(mode)) do
        BoundCall.trace(dir, text, signature: "") do |typing|
          errors = typing.errors.map do |d|
            loc = d.location
            [loc.respond_to?(:start_line) ? loc.start_line : loc.line, d.diagnostic_code]
          end.sort
          selected = []
          types = typing.source.node.children.each_slice(5).map do |nodes|
            exp = nodes.fetch(1).children.last
            send = exp.type == :tapp ? exp.children.first : exp
            call = typing.call_of(node: send)
            selected << call.actual_method_type.to_s
            nodes.map { |n| typing.type_of(node: n).to_s }
          end
        end
      end
      { checks:, types:, selected:, errors: }
    end
  end

  def runtime(builder)
    runner = +"require 'json'\n"
    cases.each do |row|
      i = row[:i]
      runner << <<~RUBY_SOURCE
        result = begin
        #{row[:source]}
        rescue NoMethodError => e
          raise unless e.name == :bit_length && e.receiver.equal?(target#{i}.last)
          "NoMethodError"
        end
        puts JSON.generate(returned: xs#{i}.equal?(ys#{i}), shared: xs#{i}.equal?(target#{i}),
                           original: xs#{i}, target: target#{i}, result: result)
      RUBY_SOURCE
    end
    out, err, status = Open3.capture3(Gem.ruby, "-e", runner)
    raise err unless status.success?
    checker = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    int = RBS::Parser.parse_type(INT)
    wide = RBS::Parser.parse_type(WIDE)
    rows = out.lines.map { JSON.parse(_1, symbolize_names: true) }
    raise "missing observations" unless rows.size == cases.size
    cases.zip(rows).map do |row, actual|
      type = row[:mode] == :wider ? wide : int
      actual.merge(source_ok: checker.value(actual[:original], int), target_ok: checker.value(actual[:target], type))
    end
  end

  def reports
    _, builder = ArrayConvert.contracts
    workers = [:installed, :supplied].to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise err unless status.success?
      [mode, JSON.parse(out)]
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      File.write("#{dir}/Steepfile", BoundCall::CONFIG)
      File.write("#{dir}/probe.rb", text)
      tools = [:steep, :scarp].to_h do |checker|
        [checker, { default: BoundCall.diagnostics(dir, checker, false),
                    hints: BoundCall.diagnostics(dir, checker, true) }]
      end
      { cases:, decisions:, workers:, tools:, runtime: runtime(builder) }
    end
  end

  # Encode only the three observed literal values.
  def literal(value)
    { 1 => "(.scalar (.integer 1))", 2 => "(.scalar (.integer 2))",
      "" => '(.scalar (.string ""))' }.fetch(value)
  end

  def snapshot(values)
    "[#{values.map { literal(_1) }.join(', ')}]"
  end

  def lean(data)
    lines = ["import Rbs.ArrayAlias", "open Rbs.ArrayAlias Rbs.Reader",
             "private def int : Domain := ⟨false, .integer⟩",
             "private def wide : Domain := ⟨false, .union .integer .string⟩"]
    data[:cases].zip(data[:runtime]).each do |row, observed|
      shared = observed.fetch(:shared)
      value = literal(row[:value])
      original = snapshot(observed.fetch(:original))
      target = snapshot(observed.fetch(:target))
      name = row[:mode] == :wider ? "wide" : "int"
      key = shared ? name : "#{name}-copy"
      decision = data[:decisions].fetch(key).fetch("ok")
      lines << "example : check #{shared} int #{name} #{name} = #{decision} := by decide +kernel"
      lines << "example : original #{shared} [.scalar (.integer 1)] #{value} = #{original} := by rfl"
      lines << "example : original true [.scalar (.integer 1)] #{value} = #{target} := by rfl"
      lines << "example : conforms int #{original} = #{observed.fetch(:source_ok)} ∧ " \
               "conforms #{name} #{target} = #{observed.fetch(:target_ok)} := by decide +kernel"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(ArrayAlias.worker(ARGV.fetch(1).to_sym))
  else
    data = ArrayAlias.reports
    puts ARGV == ["--lean"] ? ArrayAlias.lean(data) : JSON.pretty_generate(data)
  end
end
