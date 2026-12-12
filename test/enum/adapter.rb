# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"

# Use exactly the two method signatures that the static checkers see.
probe = File.read(File.join(__dir__, "probe.rbs"))
methods = probe.lines.drop(1).take_while { |line| line != "end\n" }.join
generated = <<~RBS
  class ::Order
    include ::Order::_Record
  end
  interface ::Order::_Record
  #{methods}end
RBS
facts = File.read(File.join(__dir__, "../reader/facts.json"))

def run(expected, facts, generated)
  executable = File.expand_path("../../script/enum_writer.rb", __dir__)
  Dir.mktmpdir do |dir|
    paths = %w[facts.json order.rbs].map { File.join(dir, _1) }
    paths.zip([facts, generated]) { |file, text| File.binwrite(file, text) }
    out, err, status = Open3.capture3(Gem.ruby, executable, "Order#status", *paths)
    abort "#{out} #{err}" unless status.exitstatus == expected
    row = JSON.parse(out)
    abort out unless row.fetch("status") == %w[consistent inconsistent unsupported].fetch(expected)
    if expected == 2
      abort out unless row.keys.sort == %w[reason status]
    else
      abort out unless row.fetch("scope") == "successful_identity_string_enum_writes_only"
      abort out unless row.fetch("sha256").values_at("facts", "generated") == paths.map { Digest::SHA256.file(_1).hexdigest }
      row
    end
  end
end

valid = { "ok" => true, "failed" => [] }
def reject(written, read)
  { "ok" => false, "failed" => ["decoded_value"], "witness" => { "written" => written, "read" => read } }
end

original = run(1, facts, generated)
abort original.inspect unless original["labels"] == %w[pending paid shipped] &&
                              original["writers"] == { "keyword" => %w[pending paid shipped], "string_key" => "String" } &&
                              original["checks"] == { "keyword" => valid, "string_key" => reject("unmapped", nil) }
nullable = generated.sub('"shipped")', '"shipped")?')
both = run(0, facts, nullable)
abort both.inspect unless both["checks"].values == [valid, valid]
narrow = run(1, facts, nullable.sub(' | "shipped")?', ')?'))
abort narrow.inspect unless narrow["checks"].values == [reject("shipped", "shipped")] * 2
# Removing a label from the decoder leaves the writer admitting it.
lost = run(1, facts.sub(', "shipped"]', "]"), generated)
abort lost.inspect unless lost.dig("checks", "keyword") == reject("shipped", nil)

bad_facts = [
  facts.sub('"enums"', '"other"'),
  facts.sub('["pending", "paid", "shipped"]', "[]"),
  facts.sub('["pending",', '[null,'),
  facts.sub('["pending",', '["paid",'),
  facts.sub('"enums": [', '"enums": [{"attribute":"status"},')
]
bad_generated = [
  generated.sub("::Hash[::String, untyped]", "::Hash[::Symbol, untyped]"),
  generated.sub("::Hash[::String, untyped]", "::Hash[::String, ::Integer]"),
  generated.sub("?status:", "?other:"),
  generated.sub('?status: ("pending"', '?status: (untyped'),
  generated.sub("def update_columns:", "def self.update_columns:"),
  generated.sub("include ::Order::_Record", "include ::Order::_Record\n  alias update_columns other"),
  generated.sub("def update_columns:", "def update_columns: () -> bool\n                  |"),
  generated.sub("def status:", "def status: () -> String\n  def status:")
]
bad_facts.each_with_index do |text, i|
  abort "ineffective fact mutation #{i}" if text == facts
  run(2, text, generated)
end
bad_generated.each_with_index do |text, i|
  abort "ineffective signature mutation #{i}" if text == generated
  run(2, facts, text)
end
puts "Enum adapter: 4 comparisons, #{bad_facts.size + bad_generated.size} unsupported inputs."

def calls(code, facts, generated, parameter)
  executable = File.expand_path("../../script/enum_call.rb", __dir__)
  consumer = "class Consumer\n  def accept: (#{parameter}) -> void\nend\n"
  Dir.mktmpdir do |dir|
    paths = %w[facts.json order.rbs consumer.rbs].map { File.join(dir, _1) }
    paths.zip([facts, generated, consumer]) { |file, text| File.binwrite(file, text) }
    out, err, status = Open3.capture3(Gem.ruby, executable, "Order#status", "Consumer#accept", *paths)
    abort "#{out} #{err}" unless status.exitstatus == code
    report = JSON.parse(out)
    abort out unless report.fetch("status") == %w[direct_possible direct_blocked unsupported].fetch(code)
    if code == 2
      abort out unless report.keys.sort == %w[reason status]
    else
      abort out unless report.fetch("scope") == "decoded_string_writes_to_parameter_only"
      report
    end
  end
end

direct = calls(1, facts, generated, "String")
abort direct.inspect unless direct.fetch("writes") == original && direct.dig("static", "status") == "compatible" &&
                            direct.fetch("calls") == {
                              "keyword" => { "direct" => valid, "if_captured_truthy" => valid },
                              "string_key" => { "direct" => reject("unmapped", nil), "if_captured_truthy" => valid }
                            }
changed_reader = calls(1, facts, nullable, "String")
abort changed_reader.inspect unless changed_reader.fetch("writes") == both &&
                                   changed_reader.fetch("calls") == direct.fetch("calls") &&
                                   changed_reader.dig("static", "status") == "reader_mismatch"
changed_param = calls(0, facts, generated, "String?")
abort changed_param.inspect unless changed_param.fetch("writes") == original &&
                                  changed_param.fetch("calls").values.all? { _1.values == [valid, valid] }
restricted = calls(1, facts, generated, '"pending" | "paid"')
restricted.fetch("calls").each_value do |policies|
  abort restricted.inspect unless policies.fetch("if_captured_truthy") == reject("shipped", "shipped")
end
calls(2, facts, generated, "untyped")
calls(2, facts, bad_generated.first, "String")
puts "Enum to parameter: 4 comparisons, 2 unsupported inputs."
