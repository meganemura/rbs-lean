# frozen_string_literal: true

# The examples in ScalarExpr.lean test the theorem's executable function.
# Here exercise the JSON boundary independently, including escaped strings.
require "json"
require "open3"

big = 10**60
literal = ->(v) { { literal: v } }
examples = [
  [["Integer"], [0, -big, 7].map(&literal), big + 1],
  [["String"], ["", "s", "ss", "🫖"].map(&literal), "sss"],
  [[literal.call("a\n🥛")], ["Integer"], "a\n🥛"],
  [[literal.call("Integer")], ["Integer"], "Integer"],
  [[literal.call(-big)], [literal.call(-big), "String"], nil],
  [[literal.call("1"), literal.call(1)], ["Integer"], "1"],
  [["String", "Integer", "String"], ["Integer", "String"], nil]
]
bad = [[], [1], ["Symbol"], [nil], [false], [["String"]], { required: true },
       *[nil, true, 1.25, [], {}].map { |v| [literal.call(v)] }, [{ literal: 1, hidden: 2 }]]
bad_input = bad.flat_map do |x|
  [[x, ["String"]], [["Integer"], x]].map { |s, t| JSON.generate(id: "bad", source: s, target: t) }
end
bad_input << '{"id":"bad","source":[{"literal":1,"literal":"1"}],"target":["String"]}'
requests = examples.each_with_index.map { |(s, t, _), i| JSON.generate(id: i.to_s, source: s, target: t) }
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
output, err, status = Open3.capture3(bin, "--scalar", stdin_data: (bad_input + requests).join("\n"))
abort err unless status.success?
results = output.lines.map { |line| JSON.parse(line, symbolize_names: true) }
bad_input.each do |request|
  row = results.shift
  next if row && row.keys.sort == %i[error id] && row[:id] == "bad" && row[:error].is_a?(String)

  abort "Expected input error for #{request}, got #{row.inspect}"
end
expected = examples.each_with_index.map do |(_, _, v), i|
  v.nil? ? { id: i.to_s, ok: true } : { id: i.to_s, ok: false, witness: v }
end
abort "unexpected scalar results: #{results.inspect}" unless results == expected
puts "Passed #{examples.size} scalar substitutions and #{bad_input.size} input errors."
