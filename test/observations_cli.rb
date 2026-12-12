# frozen_string_literal: true

require "open3"
require "json"

# Membership is independent of agreement. Check all triples, including
# inconsistent artifacts, in one stream with bad requests at its head.
large = -(2**100)
values = [nil, 0, large, 3, "paid", "雪", ""]
domains = [
  ["String", false, ["paid", "雪", ""]],
  ["String", true, [nil, "paid", "雪", ""]],
  ["Integer", false, [0, large, 3]],
  [[{ literal: "paid" }, { literal: "雪" }], false, ["paid", "雪"]],
  [[{ literal: large }, { literal: "" }], true, [nil, large, ""]]
]
keys = %i[facts generated parameter]
valid = []
expected = []
domains.product(domains, domains, values).each_with_index do |(*types, value), index|
  failed = []
  contracts = keys.zip(types).to_h do |key, (type, nullable, admitted)|
    failed << key.to_s unless admitted.include?(value)
    [key, { required: true, nullable:, type: }]
  end
  id = "obs-#{index}"
  valid << JSON.generate(contracts.merge(id:, value:))
  expected << { id:, ok: failed.empty?, failed: }
end
base = JSON.parse(valid.first, symbolize_names: true)
bad = [
  base.except(:value), base.except(:parameter), base.merge(extra: 1),
  base.merge(facts: base[:facts].merge(required: false)),
  base.merge(generated: base[:generated].merge(type: [])),
  base.merge(parameter: base[:parameter].merge(extra: true)),
  *[true, false, 1.5, [], {}].map { base.merge(value: _1) }
].map { JSON.generate(_1) }
bad << valid.first.sub('"value":null', '"value":null,"v\u0061lue":"paid"')
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
out, err, code = Open3.capture3(bin, "--observe", stdin_data: (bad + valid).join("\n"))
abort err unless code.success?
results = out.lines.map { JSON.parse(_1, symbolize_names: true) }
bad.each do |line|
  row = results.shift
  abort "#{line}: #{row}" unless row.keys.sort == %i[error id] && row[:id] == base[:id] && row[:error].is_a?(String)
end
abort "wrong observation count" unless expected.size == results.size
expected.zip(results).each { |want, got| abort "#{want} != #{got}" unless want == got }
puts "Passed #{expected.size} reader observations and #{bad.size} input errors."
