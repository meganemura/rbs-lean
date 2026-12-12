# frozen_string_literal: true

require_relative "../../script/extract_assertion"

data = ExtractAssertion.report
wide = "::Array[(::String | ::Integer)]"
narrow = "::Array[::Integer]"
{
  before: [wide, "producer", [], [1], []],
  legacy: [narrow, "saved", [narrow], [1], []],
  carried: [wide, "producer", [wide], [1], []],
  legacy_write: [narrow, "saved", [narrow, narrow], [1, "tea"], ["Ruby::ArgumentTypeMismatch"]],
  carried_write: [wide, "producer", [wide, wide], [1, "tea"], []]
}.each do |name, (producer, role, reads, runtime, errors)|
  row = data.fetch(name)
  raise [name, row].inspect unless row.values_at(:producer, :reads, :runtime) == [producer, reads, runtime] &&
    row[:asserted] == [role, producer, wide] && row[:tools] == { steep: errors, scarp: errors } &&
    row[:consumer] == data[:before][:consumer] && row[:conforming] == [runtime == [1], true]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ExtractAssertionProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, ExtractAssertion.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:legacy_write][:elements] = data[:carried_write][:elements]
  data[:legacy][:asserted][0] = data[:before][:asserted][0]
  File.write(path, ExtractAssertion.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected false assertion and producer claims to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("domain_legacy_write = integerArray") && out.include?("role_before ≠ role_legacy")
end

puts "Extracted assertions: replayed both Tydy versions and identified the array producer."
puts "The same consumer hid a narrowed local. Both checkers and Lean distinguished the string append."
