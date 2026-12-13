# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/block_repeat"

data = BlockRepeat.report

def expect_runtime(row, count, events)
  key = count == 1 ? :one : :two
  value = row.fetch(key).fetch("value")
  got = row.fetch(key).fetch("events")
  raise [count, row].inspect unless value == Array.new(count, "cup") && got == events
end

expect_runtime(data.fetch(:inside), 1, ["key"])
expect_runtime(data.fetch(:inside), 2, %w[key key])
expect_runtime(data.fetch(:outside), 1, ["key"])
expect_runtime(data.fetch(:outside), 2, ["key"])
expect_runtime(data.fetch(:pure_in), 1, [])
expect_runtime(data.fetch(:pure_in), 2, [])
expect_runtime(data.fetch(:pure_out), 1, [])
expect_runtime(data.fetch(:pure_out), 2, [])

%i[pure_read pure_written].each do |name|
  row = data.fetch(name).fetch(:one)
  raise [name, row].inspect unless row == { "status" => "ok", "value" => "cup", "events" => [] }
end

data.each_value do |row|
  raise row.inspect unless row[:scarp][:diagnostics] == []
  fetches = row[:scarp][:calls].select { _1[:method] == "fetch" }
  maps = row[:scarp][:calls].select { _1[:method] == "map" }
  fetches.each do |call|
    raise call.inspect unless call[:kind] == "typed" && call[:decls] == ["::Hash#fetch"] &&
      call[:return_type] == "::String" && call[:line] == 1180 &&
      call[:type] == "(::Hash::_Key key) -> V"
  end
  maps.each do |call|
    raise call.inspect unless call[:kind] == "typed" && call[:decls] == ["::Array#map"] &&
      call[:return_type] == "::Array[::String]" && call[:line] == 1288 &&
      call[:type] == "[T] () { (E item) -> T } -> ::Array[T]"
  end
end

raise "plain fetch lost its map" unless data[:pure_read][:scarp][:calls].none? { _1[:method] == "map" }
raise "map missing" unless data[:inside][:scarp][:calls].any? { _1[:method] == "map" }

Dir.mktmpdir do |dir|
  path = File.join(dir, "BlockRepeatProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, BlockRepeat.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep both cup results of the two-element run and drop one key event.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:inside][:two]["events"] = ["key"]
  File.write(path, BlockRepeat.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the dropped repeated event to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_inside_2")
end

puts "Block repeat: one run agrees and two runs record two key events."
puts "Lean rejected a two-element result that dropped one of those events."
