# frozen_string_literal: true

require_relative "bound_recovery"

module BoundClient
  module_function

  PROVIDERS = {
    first: BoundRecovery::PROVIDER,
    second: BoundRecovery::PROVIDER.gsub("p.upcase", "b.upcase"),
    direct: BoundRecovery::PROVIDER.gsub("    p.upcase\n", "")
  }.freeze

  def calls
    BoundRecovery.calls.select { _1[:group] == :values }.map do |row|
      id, p, b, method = row.values_at(:line, :p, :b, :name)
      # Distinct values let us identify the receiver even for identical types.
      x = p == "String" ? "p" : 1
      y = b == "String" ? "b" : 2
      source = "out#{id} = Plain.#{method}(#{x.inspect}, #{y.inspect}) # $ #{p}, #{b}\nout#{id}.upcase\n"
      { id:, line: 2 * id - 1, method:, p: x, b: y, source: }
    end
  end

  def text
    calls.map { _1[:source] }.join
  end

  def runtime(dir, source)
    path = File.join(dir, "provider.rb")
    File.write(path, source)
    # Keep the two client lines contiguous. The sentinel records delivery
    # independently of the exception receiver or the reported backtrace.
    driver = +"require 'json'\nrequire_relative 'provider'\nsentinel = Object.new\n"
    calls.each do |row|
      id = row[:id]
      driver << <<~DRIVER
        out#{id} = sentinel
        begin
          final = begin
        #{row[:source]}
          end
          puts JSON.generate(value: out#{id}, final: final, delivered: true)
        rescue NoMethodError => e
          loc = e.backtrace_locations.first
          delivered = !out#{id}.equal?(sentinel)
          puts JSON.generate(value: delivered ? out#{id} : nil, delivered: delivered,
            receiver: e.receiver, operation: e.name, file: File.basename(loc.path), label: loc.base_label)
        end
      DRIVER
    end
    file = File.join(dir, "client.rb")
    File.write(file, driver)
    out, err, status = Open3.capture3(Gem.ruby, file)
    raise err unless status.success?
    out.lines.map { JSON.parse(_1) }
  end

  def worker(apply)
    require "steep"
    Dir.mktmpdir do |dir|
      errors = types = trace = nil
      checks = BoundStages.comparisons(apply) do
        trace = BoundCall.trace(dir, text, signature: BoundRecovery::SIGNATURE) do |typing|
          errors = typing.errors.map do |d|
            loc = d.location
            [loc.respond_to?(:start_line) ? loc.start_line : loc.line, d.diagnostic_code]
          end.sort
          types = typing.source.node.children.each_slice(2).map do |assignment, consumer|
            raise "unexpected client" unless assignment.type == :lvasgn &&
              consumer.type == :send && consumer.children[1] == :upcase
            [assignment.children.last, consumer.children.first, consumer].map do |node|
              typing.type_of(node: node).to_s
            end
          end
        end
      end
      { trace:, checks:, errors:, types: }
    end
  end

  def reports
    workers = [:installed, :apply].to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise err unless status.success?
      [mode, JSON.parse(out)]
    end
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      File.write("#{dir}/sig/probe.rbs", BoundRecovery::SIGNATURE)
      File.write("#{dir}/Steepfile", BoundCall::CONFIG)
      runtime = PROVIDERS.transform_values { runtime(dir, _1) }
      tools = [:steep, :scarp].to_h do |checker|
        providers = PROVIDERS.transform_values do |source|
          File.write("#{dir}/probe.rb", source)
          BoundCall.diagnostics(dir, checker, true)
        end
        File.write("#{dir}/probe.rb", text)
        [checker, { providers:, default: BoundCall.diagnostics(dir, checker, false),
                    hints: BoundCall.diagnostics(dir, checker, true) }]
      end
      { calls:, runtime:, workers:, tools: }
    end
  end

  def outcome(observed, row)
    return ".ok" if observed.key?("final")
    case observed.fetch("file")
    when "client.rb" then ".consumerFailed"
    when "provider.rb"
      raise "wrong method" unless observed.fetch("label") == row[:method]
      return ".firstFailed" if observed["receiver"] == row[:p]
      return ".secondFailed" if observed["receiver"] == row[:b]
      raise "wrong receiver"
    else raise "unknown site"
    end
  end

  def lean(data)
    lines = ["import Rbs.BoundClient", "open Rbs.BoundClient"]
    data[:runtime].each do |provider, actual|
      raise "missing calls" unless actual.size == data[:calls].size
      data[:calls].zip(actual).each do |row, observed|
        inputs = row.values_at(:p, :b).map { _1.is_a?(String) }.join(" ")
        run = "run .#{provider} #{inputs}"
        site = outcome(observed, row)
        lines << "example : #{run} = #{site} ∧ delivered (#{run}) = #{observed.fetch('delivered')} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(BoundClient.worker(ARGV.fetch(1) == "apply"))
  else
    data = BoundClient.reports
    puts ARGV == ["--lean"] ? BoundClient.lean(data) : JSON.pretty_generate(data)
  end
end
