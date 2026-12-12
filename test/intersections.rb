# frozen_string_literal: true

# The expressions below distinguish 0, 1, "s", and all other members
# of their two base types. Compute expected sets independently in Ruby.
require "json"
require "open3"

int = ["Integer"]
str = ["String"]
zero = [{ literal: 0 }]
one = [{ literal: 1 }]
s = [{ literal: "s" }]
meet = ->(*args) { [{ intersection: args }] }
bottom = meet.call(int, str)
types = [
  [int, [0, 1, :integer]], [str, ["s", :string]], [zero, [0]], [s, ["s"]],
  [bottom, []], [meet.call(zero, one), []], [bottom + one, [1]],
  [meet.call(str + one, zero + one), [1]], [meet.call(str + int, int), [0, 1, :integer]],
  [meet.call(zero + one, int, one + s), [1]],
  [meet.call(str, meet.call(int + s, s + one)), ["s"]],
  [meet.call(str, bottom + int), []],
  [meet.call(int + str, int + str), [0, 1, :integer, "s", :string]]
]
requests = []
expected = []
types.product(types).each do |(src, a), (dst, b)|
  next unless (src + dst).any? { |x| x.is_a?(Hash) && x.key?(:intersection) }
  requests << JSON.generate(id: requests.size.to_s, source: src, target: dst)
  expected << [a.empty?, b.empty?, a - b]
end
invalid = [nil, false, [], [int], [int, []], ["Integer", str], [str, [false]], [str, [{ intersection: [] }]]]
bad = invalid.map { |v| [{ intersection: v }] }
bad << [{ intersection: [str, int], literal: 1 }]
bad = bad.flat_map do |t|
  [[int, t], [t, int]].map { |a, b| JSON.generate(id: "bad", source: a, target: b) }
end
bad << '{"id":"bad","source":[{"intersection":[["Integer"],["Integer"]],"intersection":[]}],"target":["Integer"]}'
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
out, err, status = Open3.capture3(bin, "--scalar", stdin_data: (bad + requests).join("\n"))
abort err unless status.success?
rows = out.lines.map { |line| JSON.parse(line, symbolize_names: true) }
abort "wrong row count" unless rows.size == bad.size + requests.size
bad.each do |input|
  row = rows.shift
  abort "accepted #{input}" unless row.keys.sort == %i[error id] && row[:id] == "bad"
end
expected.each_with_index do |(src_empty, dst_empty, diff), i|
  row = rows.fetch(i)
  metadata = { id: i.to_s, ok: diff.empty?, source_empty: src_empty, target_empty: dst_empty }
  abort "#{requests[i]}: #{row}" unless row.except(:witness) == metadata && row.key?(:witness) == !diff.empty?
  next if diff.empty?

  value = row.fetch(:witness)
  category = case value
             when 0, 1, "s" then value
             when String then :string
             when Integer then :integer
             else abort "unexpected witness #{value.inspect}"
             end
  abort "invalid witness #{requests[i]}: #{row}" unless diff.include?(category)
end
puts "Passed #{requests.size} intersection checks and #{bad.size} input errors."
