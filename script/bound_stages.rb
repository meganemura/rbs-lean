# frozen_string_literal: true

require_relative "bound_call"
require_relative "bound_rename"

# Each run gets its own process. No installed source or signature is written.
module BoundStages
  module_function

  MODES = { installed: [false, false], rename: [true, false],
            apply: [false, true], both: [true, true] }.freeze

  # Restrict the intervention to the explicit upper-bound comparison.
  # An independent call/return trace records the actual operands and verdict.
  def comparisons(apply)
    method = Steep::TypeConstruction.instance_method(:try_method_type)
    comparison = Steep::TypeConstruction.instance_method(:no_subtyping?)
    file, first = method.source_location
    source = File.readlines(file)
    anchor = "if result = no_subtyping?(sub_type: type.value, super_type: upper_bound)"
    line = source.each_index.find { |i| i >= first && source[i].strip == anchor } or raise "unknown checker"
    rows = {}
    pending = nil
    active = nil
    step = TracePoint.new(:line) do |ev|
      next unless ev.lineno == line + 1
      binding = ev.binding
      get = binding.method(:local_variable_get)
      id = get.call(:tapp).line
      raise "unexpected comparison" if pending || active
      bound = get.call(:upper_bound)
      names = get.call(:type_param_names).take(get.call(:index))
      earlier = get.call(:args_)
      if apply
        # A forward reference needs the supplied later argument. This
        # experiment uses only complete, explicitly supplied type lists.
        if apply == :all
          names = get.call(:type_param_names)
          supplied = get.call(:type_args).map(&:value)
          raise "incomplete explicit application" unless supplied.size == names.size
        else
          supplied = earlier
        end
        subst = Steep::Interface::Substitution.build(names, supplied)
        binding.local_variable_set(:upper_bound, bound.subst(subst))
      end
      pending = { original: bound.to_s, prefix: earlier.map(&:to_s) }
      (rows[id] ||= []) << pending
    end
    probe = TracePoint.new(:call, :return) do |ev|
      if ev.event == :call && pending
        active, pending = pending, nil
        active[:operands] = [:sub_type, :super_type].map { ev.binding.local_variable_get(_1).to_s }
      elsif ev.event == :return && active
        active[:accepted] = ev.return_value.nil?
        active = nil
      end
    end
    step.enable(target: method) { probe.enable(target: comparison) { yield } }
    raise "incomplete comparison trace" if active || pending
    rows
  end

  def measure(apply, &block)
    rows = comparisons(apply, &block)
    raise "unexpected comparison count" unless rows.size == 36 && rows.values.all? { _1.size == 1 }
    rows.transform_values(&:first)
  end

  def worker(mode)
    require "steep"
    rename, apply = MODES.fetch(mode)
    RBS::AST::TypeParam.singleton_class.prepend(BoundRename::RootSubstitution) if rename
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "sig/probe.rbs"
      path.dirname.mkdir
      path.write(BoundCall::SIGNATURE)
      table = BoundCall.contracts(path)
      text = BoundCall.calls.map { _1[:source] }.join("\n") + "\n"
      trace = errors = nil
      checks = measure(apply) do
        trace = BoundCall.trace(dir, text) do |typing|
          errors = typing.errors.map do |diagnostic|
            loc = diagnostic.location
            [loc.respond_to?(:start_line) ? loc.start_line : loc.line, diagnostic.diagnostic_code]
          end.sort
        end
      end
      { table:, checks:, trace:, errors: }
    end
  end

  def reports
    MODES.keys.to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise "worker failure #{err}" unless status.success?
      data = JSON.parse(out)
      [:trace, :checks].each { |key| data.fetch(key.to_s).transform_keys! { Integer(_1) } }
      [mode, data]
    end
  end

  def domain(name)
    { "Integer" => "⟨false, .integer⟩", "String" => "⟨false, .string⟩" }.fetch(name.delete_prefix("::"))
  end

  # Ground the comparison and its result directly in the no_subtyping? trace.
  def lean(reports)
    lines = ["import Rbs.BoundStages", "open Rbs.BoundStages"]
    reports.each do |mode, data|
      apply = MODES.fetch(mode).last
      BoundCall.calls.each do |row|
        observation = data["checks"][row[:line]] or next
        source = data["table"].fetch(row[:name]).fetch("generated")
        upper = { "first" => ".first", "second" => ".second",
                  "fixed" => "(.fixed ⟨false, .string⟩)" }.fetch(source)
        a, p = observation.fetch("prefix").map { domain(_1) }
        sub, sup = observation.fetch("operands")
        actual = %w[A P].include?(sup) || /\AA@\d+\z/.match?(sup) ? "none" : "some #{domain(sup)}"
        lines << "example : operand #{apply} #{upper} #{a} #{p} = #{actual} := by rfl"
        lines << "example : fits (#{actual}) #{domain(sub)} = #{observation.fetch('accepted')} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(BoundStages.worker(ARGV.fetch(1).to_sym))
  else
    rows = BoundStages.reports
    puts ARGV == ["--lean"] ? BoundStages.lean(rows) : JSON.pretty_generate(rows)
  end
end
