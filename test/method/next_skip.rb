# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/next_skip"

data = NextSkip.report

def expect_many(row, step, value, events)
  got = row.fetch(step)
  raise [step, got].inspect unless got.fetch("status") == "ok" && got.fetch("value") == [value] &&
    got.fetch("events") == events
end

expect_many(data.fetch(:after), :skip, "", [])
expect_many(data.fetch(:after), :run, "cup", ["key"])
expect_many(data.fetch(:before), :skip, "", ["key"])
expect_many(data.fetch(:before), :run, "cup", ["key"])
expect_many(data.fetch(:kept), :skip, "", [])
expect_many(data.fetch(:kept), :run, "cup", ["key"])
expect_many(data.fetch(:pure_after), :skip, "", [])
expect_many(data.fetch(:pure_after), :run, "cup", [])

%i[pure_read pure_written].each do |name|
  row = data.fetch(name).fetch(:run)
  raise [name, row].inspect unless row == { "status" => "ok", "value" => "cup", "events" => [] }
end

LITERAL = %i[pure_after pure_written].freeze

data.each do |name, row|
  raise row.inspect unless row[:scarp][:diagnostics] == []
  row[:scarp][:calls].each do |call|
    case call[:method]
    when "fetch"
      argument = LITERAL.include?(name) ? "::Hash::_Key" : "::Symbol"
      raise call.inspect unless call[:kind] == "typed" && call[:decls] == ["::Hash#fetch"] &&
        call[:return_type] == "::String" && call[:argument] == argument &&
        call[:line] == 1180 && call[:type] == "(::Hash::_Key key) -> V"
    when "map"
      raise call.inspect unless call[:kind] == "typed" && call[:decls] == ["::Array#map"] &&
        call[:return_type] == "::Array[::String]" && call[:line] == 1288 &&
        call[:type] == "[T] () { (E item) -> T } -> ::Array[T]"
    when "key"
      raise call.inspect unless call[:kind] == "typed" && call[:decls] == ["::Tray#key"] &&
        call[:return_type] == "::Symbol"
    else
      raise call.inspect
    end
  end
end

raise "map missing" unless data[:after][:scarp][:calls].any? { _1[:method] == "map" }
raise "plain fetch gained a map" unless data[:pure_read][:scarp][:calls].none? { _1[:method] == "map" }

Dir.mktmpdir do |dir|
  path = File.join(dir, "NextSkipProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, NextSkip.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the skipped result and add the event next had left out.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:after][:skip]["events"] = ["key"]
  File.write(path, NextSkip.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the added skipped event to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_after_skip")
end

puts "Next skip: a skipped iteration records no key, and the hoist adds one."
puts "Lean rejected a skipped result that added that event."
