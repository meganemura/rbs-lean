# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/safe_skip"

data = SafeSkip.report
{
  effect: [:effect, { "status" => "ok", "value" => nil, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => ["key"] }, "::Symbol"],
  forced: [:forced, { "status" => "ok", "value" => nil, "events" => ["key"] }, { "status" => "ok", "value" => "cup", "events" => ["key"] }, "::Symbol"],
  symbol: [:symbol, { "status" => "ok", "value" => nil, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => [] }, "::Hash::_Key"],
  extracted: [:extracted, { "status" => "ok", "value" => nil, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => [] }, "::Symbol"]
}.each do |name, (mode, absent, present, argument)|
  row = data.fetch(name)
  raise [name, row].inspect unless row[:mode] == mode && row[:nil] == absent && row[:present] == present &&
    row[:call][:diagnostics] == [] && row[:call][:kind] == "typed" &&
    row[:call][:decls] == ["::Hash#fetch"] && row[:call][:argument] == argument &&
    row[:call][:expression] == "(::String | nil)" && row[:call][:line] == 1180 &&
    row[:call][:type] == "(::Hash::_Key key) -> V"
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "SafeSkipProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, SafeSkip.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the nil result of the forced edit but drop the key event that
  # ran before the nil check. Lean must reject that observation.
  fabricated = data.transform_values { |row| row.merge(nil: row[:nil].dup) }
  fabricated[:forced][:nil]["events"] = []
  File.write(path, SafeSkip.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the omitted nil side effect to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_forced_nil")
end

puts "Safe navigation: reproduced the effectful argument Tydy refused and the symbol it wrote."
puts "Lean verified nil skipping and rejected a forced replay that dropped the key event."
