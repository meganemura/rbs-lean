# frozen_string_literal: true

require_relative "../../script/index_exception"

data = IndexException.report
{
  failing: [:failing, :original, { "status" => "raised", "error" => "RuntimeError", "message" => "missing receiver", "events" => ["receiver"] }],
  forced: [:failing, :extracted, { "status" => "raised", "error" => "RuntimeError", "message" => "missing receiver", "events" => %w[offset receiver] }],
  literal: [:literal, :original, { "status" => "ok", "value" => "t", "events" => ["offset"] }],
  extracted: [:literal, :extracted, { "status" => "ok", "value" => "t", "events" => ["offset"] }]
}.each do |name, (receiver, mode, runtime)|
  row = data.fetch(name)
  raise [name, row].inspect unless row[:source].values_at(:receiver, :mode) == [receiver, mode] &&
    row[:runtime] == runtime && row[:tools] == { scarp: [] } &&
    row[:call] == data[:failing][:call] && row[:call][:selected] == :range &&
    row[:call][:expression] == "(::String | nil)" &&
    row[:call][:decls] == ["::String#[]"] && row[:call][:argument] == "::Range[::Integer]" &&
    row[:call][:kind] == "typed" && row[:call][:line] == 1417 &&
    row[:call][:type] == "(::range[::int?] range) -> ::String?"
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "IndexExceptionProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, IndexException.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the same final exception on the forced edit but drop the preceding
  # offset event. Lean must reject this false replay.
  fabricated = data.transform_values { |row| row.merge(runtime: row[:runtime].dup) }
  fabricated[:forced][:runtime]["events"] = ["receiver"]
  File.write(path, IndexException.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the missing preceding event to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_forced")
end

puts "Index exception: reproduced the failing receiver that Tydy refused and the literal control it wrote."
puts "Lean verified early-exception skipping and rejected a forced replay that dropped the preceding offset event."
