# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/short_circuit"

data = ShortCircuit.report
clause = { "line" => 1180, "type" => "(::Hash::_Key key) -> V", "expression" => "::String", "diagnostics" => [] }
{
  and_key: ["::Symbol", { "status" => "ok", "value" => false, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => ["key"] }],
  and_forced: ["::Symbol", { "status" => "ok", "value" => false, "events" => ["key"] }, { "status" => "ok", "value" => "cup", "events" => ["key"] }],
  and_sym: ["::Hash::_Key", { "status" => "ok", "value" => false, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => [] }],
  and_pure: ["::Symbol", { "status" => "ok", "value" => false, "events" => [] }, { "status" => "ok", "value" => "cup", "events" => [] }],
  or_key: ["::Symbol", { "status" => "ok", "value" => "cup", "events" => ["key"] }, { "status" => "ok", "value" => true, "events" => [] }],
  or_forced: ["::Symbol", { "status" => "ok", "value" => "cup", "events" => ["key"] }, { "status" => "ok", "value" => true, "events" => ["key"] }],
  or_sym: ["::Hash::_Key", { "status" => "ok", "value" => "cup", "events" => [] }, { "status" => "ok", "value" => true, "events" => [] }],
  or_pure: ["::Symbol", { "status" => "ok", "value" => "cup", "events" => [] }, { "status" => "ok", "value" => true, "events" => [] }]
}.each do |name, (argument, on_false, on_true)|
  row = data.fetch(name)
  call = row.fetch(:call)
  raise [name, row].inspect unless call[:argument] == argument && call[:diagnostics] == clause["diagnostics"] &&
    call[:expression] == clause["expression"] && call[:line] == clause["line"] && call[:type] == clause["type"] &&
    row[:false] == on_false && row[:true] == on_true
end

{
  plain: "::Hash::_Key",
  plain_saved: "::Symbol"
}.each do |name, argument|
  row = data.fetch(name)
  raise [name, row].inspect unless row[:call][:argument] == argument && row[:call][:line] == 1180 &&
    row[:call][:diagnostics] == [] && row[:present] == { "status" => "ok", "value" => "cup", "events" => [] }
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ShortCircuitProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, ShortCircuit.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the false result of `&&` but drop the key event the hoist ran.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:and_forced][:false]["events"] = []
  File.write(path, ShortCircuit.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the omitted short-circuit event to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_and_forced_skip")
end

puts "Short circuit: reproduced the effectful operand Tydy refuses and the pure fetch it writes."
puts "Lean verified a false && skips the right operand and rejected a hoist that dropped :key."
