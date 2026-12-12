# frozen_string_literal: true

require_relative "../script/matrix"

def render(sites, tail, moves)
  sites.zip(moves).map do |(leading, x, sep, y), swapped|
    leading + (swapped ? y : x) + sep + (swapped ? x : y)
  end.join + tail
end

# UTF-8, quotes, CRLF, overlapping prefixes, equal slots and delimiter
# collisions. Enumerate whole files independently of Lean's site split.
sites = [
  ["基底[", "X", ", ", "YYY"], ["]\r\n甲[", "短", ",", "長い"],
  ["] 子[", "same", " / ", "same"], ["] 乙[", "a", "a", "aa"],
  ["] \"[", "one", ", ", "one more"]
]
tail = "]\n"
before = render(sites, tail, [])
histories = [false, true].repeated_permutation(sites.size - 1).map { [true, *_1] }
by_result = histories.group_by { render(sites, tail, _1) }
base = { id: "sites", before:, sites:, tail:, after: by_result.keys.first }
requests = by_result.keys.map.with_index { |after, i| base.merge(id: i.to_s, after:) }
oracle(requests, "--swap-sites").zip(by_result.values).each do |row, matching|
  first, *rest = row.fetch("choices")
  abort row.inspect unless row.fetch("ok") && first.product(*rest) == matching
end
after = base.fetch(:after)
bad = [{ before: before + " " }, { after: before }, { after: after.chop }, { after: after + "!" },
       { sites: sites.drop(1) }, { sites: sites.reverse }, { tail: " " },
       { after: after.sub("基底", "元") }, { after: after.sub(" / ", " - ") },
       { after: after.sub("\r\n", "\n") }, { after: after.sub("one more", "one") }]
oracle(bad.map { base.merge(_1) }, "--swap-sites").each do |row|
  abort row.inspect unless !row["ok"] && row["failed"] == ["source"] && !row.key?("choices")
end
invalid = [{ sites: [] }, { sites: [[]] }, { sites: [["", "x", "", "y"]] },
           { sites: [["", "", ":", "y"]] }, { tail: nil }, { extra: true }]
input = (invalid.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--swap-sites", stdin_data: input)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == invalid.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{histories.size} source histories, #{bad.size} rejected changes and #{invalid.size} invalid inputs."
