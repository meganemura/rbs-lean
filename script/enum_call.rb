# frozen_string_literal: true

require_relative "enum_writer"

module EnumCall
  module_function

  # Test the decoded writes directly against the consumer. The generated
  # reader is a separate edge and can be too narrow or too broad.
  def check(selector, target, files)
    static, domains = Reader.prepare(selector, target, files)
    writes = EnumWriter.check(selector, files.fetch(:facts), files.fetch(:generated))
    p = domains.fetch(:parameter)
    policies = { direct: p, if_captured_truthy: p.merge(nullable: true) }
    requests = writes.fetch(:writers).flat_map do |name, writer|
      policies.map do |policy, reader|
        { id: "#{name}.#{policy}", labels: writes.fetch(:labels), writer:, reader: }
      end
    end
    rows = oracle(requests, "--enum").to_h { |r| [r.fetch("id"), r.except("id")] }
    calls = writes.fetch(:writers).keys.to_h do |name|
      [name, policies.keys.to_h { |policy| [policy, rows.fetch("#{name}.#{policy}")] }]
    end
    status = calls.values.all? { _1.fetch(:direct).fetch("ok") } ? "direct_possible" : "direct_blocked"
    { status:, scope: "decoded_string_writes_to_parameter_only", static:, writes:, calls: }
  end
end

if $PROGRAM_NAME == __FILE__
  unless ARGV.size == 5
    abort "Usage: ruby script/enum_call.rb Model#reader Class#method facts.json generated.rbs consumer.rbs"
  end
  selector, target, *paths = ARGV
  begin
    result = EnumCall.check(selector, target, Reader.read_files(paths))
    puts JSON.generate(result)
    exit(result[:status] == "direct_possible" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
