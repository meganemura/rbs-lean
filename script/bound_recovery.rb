# frozen_string_literal: true

require_relative "bound_stages"

module BoundRecovery
  module_function

  SIGNATURE = <<~RBS
    class Plain
      def self.chain: [P < String, B < P] (P, B) -> B
      def self.fixed: [P < String, B < String] (P, B) -> B
    end
  RBS

  PROVIDER = <<~RUBY_SOURCE
    class Plain
      def self.chain(p, b)
        p.upcase
        b
      end
      def self.fixed(p, b)
        p.upcase
        b
      end
    end
  RUBY_SOURCE

  def calls
    types = BoundCall::VALUES.keys
    [:values, :first_float, :second_float].product(%w[chain fixed], types, types)
      .map.with_index(1) do |(group, name, p, b), line|
        values = [p, b].map { BoundCall::VALUES.fetch(_1) }
        values[0] = "1.5" if group == :first_float
        values[1] = "1.5" if group == :second_float
        source = "Plain.#{name}(#{values.join(', ')}) # $ #{p}, #{b}"
        { group:, name:, line:, source:, p:, b:,
          first: p == "String", second: b == (name == "chain" ? p : "String") }
      end
  end

  def text
    calls.map { _1[:source] }.join("\n") + "\n"
  end

  def worker(apply)
    require "steep"
    Dir.mktmpdir do |dir|
      trace = errors = nil
      checks = BoundStages.comparisons(apply) do
        trace = BoundCall.trace(dir, text, signature: SIGNATURE) do |typing|
          errors = typing.errors.map do |diagnostic|
            loc = diagnostic.location
            [loc.respond_to?(:start_line) ? loc.start_line : loc.line, diagnostic.diagnostic_code]
          end.sort
        end
      end
      raise "unexpected comparison count" unless checks.keys.sort == calls.map { _1[:line] } &&
        checks.values.all? { _1.size == 2 }
      { checks:, trace:, errors: }
    end
  end

  def reports
    workers = [:installed, :apply].to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise err unless status.success?
      report = JSON.parse(out)
      %w[trace checks].each { |key| report.fetch(key).transform_keys! { Integer(_1) } }
      [mode, report]
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      File.write("#{dir}/sig/probe.rbs", SIGNATURE)
      File.write("#{dir}/probe.rb", text)
      File.write("#{dir}/Steepfile", BoundCall::CONFIG)
      tools = [:steep, :scarp].to_h do |checker|
        [checker, { default: BoundCall.diagnostics(dir, checker, false),
                    hints: BoundCall.diagnostics(dir, checker, true) }]
      end
      File.write("#{dir}/probe.rb", PROVIDER)
      provider = tools.keys.to_h { |checker| [checker, BoundCall.diagnostics(dir, checker, true)] }
      { signature: SIGNATURE, calls:, workers:, tools:, provider: }
    end
  end

  # The operands come from Steep's actual subtype checks. The source
  # comparisons use the explicit arguments before any recovery.
  def lean(data)
    lines = ["import Rbs.BoundRecovery", "open Rbs.BoundRecovery"]
    cap = BoundStages.domain("String")
    data[:calls].each do |row|
      p, b = row.values_at(:p, :b).map { BoundStages.domain(_1) }
      u = row[:name] == "chain" ? ".previous" : "(.fixed #{cap})"
      lines << "example : fits #{p} #{cap} = #{row[:first]} ∧ fits #{b} (raw #{u} #{p}) = #{row[:second]} := by decide +kernel"
      data[:workers].each do |mode, report|
        first, second = report["checks"].fetch(row[:line])
        sub, sup = first.fetch("operands").map { BoundStages.domain(_1) }
        lines << "example : fits #{sub} #{sup} = #{first.fetch('accepted')} := by decide +kernel"
        sub, sup = second.fetch("operands")
        observed = case sup
                   when "P" then ".pending"
                   when "untyped" then ".recovered"
                   else "(.concrete #{BoundStages.domain(sup)})"
                   end
        arg = BoundStages.domain(sub)
        result = second.fetch("accepted")
        evidence = %w[P untyped].include?(sup) ? "none" : "some #{result}"
        lines << "example : operand #{mode == :apply} #{u} #{cap} #{p} = #{observed} := by rfl"
        lines << "example : proceeds #{observed} #{arg} = #{result} ∧ evidence #{observed} #{arg} = #{evidence} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(BoundRecovery.worker(ARGV.fetch(1) == "apply"))
  else
    data = BoundRecovery.reports
    puts ARGV == ["--lean"] ? BoundRecovery.lean(data) : JSON.pretty_generate(data)
  end
end
