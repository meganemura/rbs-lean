# frozen_string_literal: true

require_relative "../../script/use_map"
require "open3"

rows = UseMapCheck.rows
strict = UseMapCheck::STRICT
lib = "::Lib::Gone"
other = "::Lib::Other"
global = "::Gone"
expected = {
  wildcard: [lib, global, strict ? :build_error : global],
  early_alias: [lib, other, strict ? :build_error : other],
  late_alias: [other, other, strict ? :build_error : other],
  explicit: [lib, lib, lib],
  plain: [global, global, global]
}
preserved = []
raise unless rows.keys == expected.keys
rows.each do |order, states|
  raise unless states.keys == [:both, :sibling, :empty]
  states.each_with_index do |(state, row), i|
    selected = expected.fetch(order).fetch(i)
    known = [[global, lib, other], [global, other], [global]].fetch(i)
    target = known.include?(selected) ? selected : nil
    method = if selected == :build_error
               :build_error
             elsif strict && !target
               :missing
             else
               "() -> #{selected}?"
             end
    raise [order, state, row].inspect unless row[:known] == known && row[:selected] == selected &&
      row[:target] == target && row[:method_type] == method && row[:fallback] == global
    next if state == :both
    preserved << [order, state] if target && states[:both][:target] == target
  end
end
raise unless preserved == [[:late_alias, :sibling], [:plain, :sibling], [:plain, :empty]]

def replay(rows)
  Dir.mktmpdir do |dir|
    path = File.join(dir, "Probe.lean")
    File.write(path, UseMapCheck.lean(rows))
    Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  end
end

out, err, status = replay(rows)
abort out + err unless status.success?
# Plant a false success that trusts an existing binding to a deleted class.
rows[:explicit][:sibling][:target] = lib
_, _, status = replay(rows)
abort "Lean accepted a dangling target" if status.success?
puts "UseMap #{RBS::VERSION} verified 15 environments. Three of ten edits preserved the reference. Rejected a dangling target."
