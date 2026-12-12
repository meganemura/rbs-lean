# frozen_string_literal: true

# Compare with concrete sets. One integer and one string outside all
# listed literals exercise base-type membership beyond fixed samples.
require "json"
require "open3"

ints = [-1, 0, 1, 2, 99]
strings = ["", "s", "t", "ss", "outside"]
lit = ->(v) { { literal: v } }
kinds = [
  ["Integer", ints], ["String", strings],
  [[0, 1].map(&lit), [0, 1]],
  [["", "s"].map(&lit), ["", "s"]],
  [[0, "s"].map(&lit), [0, "s"]],
  [["Integer", lit.call("s")], ints + ["s"]],
  [[lit.call(1), "String"], [1] + strings],
  [[lit.call(0), lit.call(0)], [0]]
]
types = kinds.product([true, false], [false, true]).map do |(type, values), required, nullable|
  [{ required:, nullable:, type: }, values]
end
book = { required: true, nullable: false, type: [lit.call("book")] }
requests = []
expected = []
types.product(types).each do |(source, a), (target, b)|
  reasons = []
  reasons << "missing_key" if !source[:required] && target[:required]
  reasons << "nil_value" if source[:nullable] && !target[:nullable]
  reasons << "scalar_type" unless (a - b).empty?
  [false, true].each do |multi|
    s = multi ? { fields: { kind: book, id: source } } : source
    t = multi ? { fields: { id: target, kind: book } } : target
    requests << JSON.generate(id: requests.size.to_s, source: s, target: t)
    expected << [multi, reasons, a - b]
  end
end

bad = [[], [{ intersection: [["Integer"], ["String"]] }], ["Symbol"], [{}], [{ literal: true }], [nil], [["String"]], ["String", false]].map do |type|
  JSON.generate(id: "bad", source: { fields: { kind: book.merge(type:) } }, target: { fields: { kind: book } })
end
bad << '{"id":"bad","source":{"type":[{"literal":0,"literal":1}],"required":true,"nullable":false},"target":{"required":true,"nullable":false}}'
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
out, err, status = Open3.capture3(bin, stdin_data: (bad + requests).join("\n"))
abort err unless status.success?
rows = out.lines.map { |s| JSON.parse(s) }
bad.each do |line|
  row = rows.shift
  abort "Expected input error: #{line}" unless row && row.keys.sort == %w[error id] && row["id"] == "bad"
end
abort "wrong response count" unless rows.size == requests.size
expected.each_with_index do |(multi, reasons, differing), i|
  row = rows.fetch(i)
  want = multi ? reasons.map { "id:#{_1}" } : reasons
  abort "#{requests[i]}: #{row}" unless row["failed"] == want && row["ok"] == want.empty? && row["id"] == i.to_s
  if want.empty?
    abort "witness on acceptance" if row.key?("witness")
    next
  end
  w = row.fetch("witness")
  abort "wrong filler: #{w}" unless w.except("id") == (multi ? { "kind" => "book" } : {})
  valid = case reasons.first
          when "missing_key" then !w.key?("id")
          when "nil_value" then w.key?("id") && w["id"].nil?
          when "scalar_type" then differing.include?(w.fetch("id"))
          end
  abort "invalid witness: #{requests[i]} #{row}" unless valid
end
puts "Passed #{requests.size} union record checks and #{bad.size} input errors."
