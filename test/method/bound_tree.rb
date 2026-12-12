# frozen_string_literal: true

require_relative "../../script/bound_tree"
require "open3"

generated = BoundTree.generated
core = BoundTree.core
rows = generated.merge(core)
raise unless rows.size == 12 && generated.size == 8
rows.each do |label, row|
  actual = BoundTree.walk(row[:root])
  raise [label, actual].inspect unless actual.sort == row[:expected].sort
  next unless generated.key?(label)
  expected = row.fetch(:expected)
  before = expected.map { |name, a, b| ["::#{name}", a, b] }
  after = expected.map { |name, a, b| [name == "Lib::Gone" ? name : "::#{name}", a, b] }
  raise label.to_s unless row[:before].sort == before.sort && row[:after].sort == after.sort
end
raise unless generated.select { |_, r| r[:restricted] }.keys == [:direct, :array, :application]
raise unless generated.values.count { _1[:root][:site]&.first == "Lib::Gone" } == 1
raise unless generated.values.flat_map { _1[:expected] }.count { _1.first == "Lib::Gone" } == 14

# The proc returns before the self binding in traversal order. Treating
# that order as source order would swap two occurrences of the same name.
proc_row = generated.fetch(:proc)
sites = proc_row.fetch(:expected)
raise unless BoundTree.walk(proc_row[:root]) == sites.values_at(0, 1, 3, 2)
raise unless BoundTree.walk(BoundTree.corrupt(proc_row, duplicate: false)).size == 3
duplicate = BoundTree.walk(BoundTree.corrupt(proc_row, duplicate: true))
raise unless duplicate.map(&:first).tally == sites.map(&:first).tally && duplicate.sort != sites.sort

[:try_convert, :store0, :store1].each do |label|
  root = core.fetch(label).fetch(:root)
  raise unless root[:children].map { _1[:kind] } == ["Variable"]
end
literals = core.fetch(:comparison).fetch(:root).fetch(:children).first.fetch(:children)
raise unless literals.map { _1[:kind] } == ["Literal"] * 3

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundTreeProbe.lean")
  File.write(path, BoundTree.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "RBS #{RBS::VERSION} covered 14 Lib::Gone occurrences in eight bounds and four core controls. Rejected missing and duplicated proc sites."
