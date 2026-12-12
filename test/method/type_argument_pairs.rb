# frozen_string_literal: true

require_relative "../../script/type_argument_pairs"

data = TypeArgumentPairs.report
runtime = {
  base: %w[left right], same: %w[left right], detached: %w[left right],
  swapped: %w[left right], reordered: %w[left right], reordered_same: %w[left right],
  nested: "outer", transferred: "outer", scope: "payload",
  moved: "payload", retyped: "payload", siblings: "right", duplicate: "left"
}
data.each do |name, row|
  raise [name, row[:ids]].inspect unless (row[:ids].uniq.size == row[:ids].size) == (name != :duplicate)
  raise [name, row].inspect unless row[:runtime] == runtime.fetch(name) &&
    row[:tools] == { steep: [], scarp: [] }
end

base = data[:base][:sites]
swapped = data[:swapped][:sites]
reordered = data[:reordered][:sites]
raise "incorrect fixtures for independent comparisons" unless base.map { _1[:site] } == swapped.map { _1[:site] } &&
  base.map { _1[:expanded] }.sort == swapped.map { _1[:expanded] }.sort &&
  base.map { _1[:site] }.sort == reordered.map { _1[:site] }.sort &&
  base.map { _1[:expanded] } == reordered.map { _1[:expanded] }

before, moved, retyped = data.values_at(:scope, :moved, :retyped).map { _1[:sites].fetch(0) }
raise [before, moved, retyped].inspect unless [before, moved, retyped].map { _1[:payload] }.uniq == ["choice, Symbol"] &&
  before[:resolved] == retyped[:resolved] && before[:resolved] != moved[:resolved] &&
  before[:expanded] != retyped[:expanded]

siblings = data[:siblings][:sites]
raise siblings.inspect unless siblings.map { _1[:site] } == %w[left right] &&
  siblings.map { _1[:stored_site] } == %w[right right] && siblings.map { _1[:comment] }.uniq.size == 1

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentPairsProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentPairs.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # A replay joining the two projections under the original call order
  # would falsely assign the old types to the reordered sites.
  previous = base.to_h { |site| site.values_at(:site, :expanded) }
  reordered.each { |site| site[:expanded] = previous.fetch(site[:site]) }
  File.write(file, TypeArgumentPairs.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the reconstructed pairing to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("compare row_base row_reordered")
end

puts "Type argument pairs: observed detached, transferred, reordered and lexically changed applications."
puts "Steep and Scarp kept default diagnostics unchanged. Ruby results matched and Lean rejected the incorrect pairing."
