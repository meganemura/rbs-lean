# frozen_string_literal: true

require "json"
require "open3"

# Independent examples for each observable row. Lean proves the general result.
types = [{}, { type: "String" }].flat_map do |kind|
  row = { id: kind.empty? ? 0 : "s" }
  [
    [kind.merge(required: true,  nullable: false), [row]],
    [kind.merge(required: true,  nullable: true),  [{ id: nil }, row]],
    [kind.merge(required: false, nullable: false), [{}, row]],
    [kind.merge(required: false, nullable: true),  [{}, { id: nil }, row]]
  ]
end

def reason(row)
  return "missing_key" if row.empty?

  row[:id].nil? ? "nil_value" : "scalar_type"
end

requests = []
expected = []
types.product(types).each_with_index do |((source, before), (target, after)), index|
  id = "case-#{index}"
  requests << JSON.generate(id:, source:, target:)
  differences = before - after
  failed = differences.map { |row| reason(row) }
  response = { id:, ok: differences.empty?, failed: }
  response[:witness] = differences.first unless differences.empty?
  expected << response
end

# Compute the product of admitted values for two independent keys.
# Keep the JSON key order opposite on each side to detect positional pairing.
pairs = types.product(types).map do |(id_type, id_rows), (age_type, age_rows)|
  rows = id_rows.product(age_rows).map do |id_row, age_row|
    id_row.merge(age_row.transform_keys { :age })
  end
  [{ id: id_type, age: age_type }, rows]
end
admitted = types.to_h
pairs.product(pairs).each_with_index do |((source, before), (target, after)), index|
  id = "pair-#{index}"
  requests << JSON.generate(id:, source: { fields: source }, target: { fields: target.to_a.reverse.to_h })
  differences = before - after
  # Classify each failing coordinate independently, but check the actual
  # whole-row witness against the full product difference.
  reasons = {}
  source.keys.sort.each do |key|
    (admitted.fetch(source[key]) - admitted.fetch(target[key])).each do |row|
      reasons["#{key}:#{reason(row)}"] = [key, row]
    end
  end
  response = { id:, ok: differences.empty?, failed: reasons.keys }
  unless differences.empty?
    key, row = reasons.values.first
    witness = source.except(key).transform_values { |type| admitted.fetch(type).last[:id] }
    witness[key] = row[:id] if row.key?(:id)
    abort "Invalid expected witness at #{id}" unless differences.include?(witness)
    response[:witness] = witness
  end
  expected << response
end

# An explicit Integer is interchangeable with the default.
requests << JSON.generate(id: "explicit", source: types[0].first.merge(type: "Integer"), target: types[0].first)
expected << { id: "explicit", ok: true, failed: [] }

# A missing age cannot erase or mistype the required name.
caller = { age: types[2].first, name: types[4].first }
requests << JSON.generate(id: "typed", source: { fields: caller }, target: { fields: caller.merge(age: types[0].first) })
expected << { id: "typed", ok: false, failed: ["age:missing_key"], witness: { name: "s" } }

# An arbitrary number of keys may be filled around a witness.
wide = %i[amount cost count id price].to_h { |key| [key, types.first.first] }
requests << JSON.generate(id: "wide", source: { fields: wide.merge(price: types[1].first) },
                          target: { fields: wide })
expected << { id: "wide", ok: false, failed: ["price:nil_value"],
              witness: { amount: 0, cost: 0, count: 0, id: 0, price: nil } }

# Put bad inputs first so the same process must recover before valid cases.
valid = JSON.parse(requests.first, symbolize_names: true)
multi = JSON.parse(requests.last, symbolize_names: true)
bad = [
  ["{", nil],
  ["", nil],
  [JSON.generate(valid.merge(id: 42)), nil],
  [JSON.generate(valid.except(:target)), valid[:id]],
  [JSON.generate(valid.merge(source: { required: "false", nullable: false })), valid[:id]],
  [JSON.generate(valid.merge(target: valid[:target].merge(type: "Symbol"))), valid[:id]],
  [JSON.generate(valid.merge(target: valid[:target].merge(type: nil))), valid[:id]],
  [JSON.generate(valid.merge(target: valid[:target].merge(type: "String", extra: true))), valid[:id]],
  [JSON.generate(valid.merge(unknown: true)), valid[:id]],
  [JSON.generate(multi.merge(target: valid[:target])), "wide"],
  [JSON.generate(multi.merge(source: { fields: {} })), "wide"],
  [JSON.generate(multi.merge(target: { fields: wide.except(:id) })), "wide"],
  [JSON.generate(multi.merge(target: { fields: wide.except(:id).merge(amount2: types.first.first) })), "wide"],
  [JSON.generate(multi.merge(target: { fields: wide.merge(id: {}) })), "wide"],
  [JSON.generate(multi.merge(target: { fields: wide, ignored: true })), "wide"]
]
# Construct these as raw JSON. A Ruby Hash would lose the first occurrence.
req = JSON.generate(types[0].first)
opt = JSON.generate(types[2].first)
duplicate_fields = [
  %Q("x":#{req},"x":#{opt}),
  %Q("x":#{opt},"x":#{req}),
  %Q("x":#{req},"\\u0078" :#{opt}),
  %Q("x":#{req},"x":#{req})
]
duplicate_fields.each do |members|
  line = %Q({"source":{"fields":{#{members}}},"target":{"fields":{"x":#{req}}},"id":"dup"})
  bad << [line, "dup"]
end
bad << [%Q({"id":"a","\\u0069d":"b","source":#{req},"target":#{req}}), nil]
bad << [%Q({"id":"nested","source":#{req},"target":{"required":true,"nullable":false,"nullable":true}}), "nested"]
bad << [%Q({"id":"root","source":#{req},"target":#{req},"source":#{opt}}), "root"]

# Braces and key-like text within strings must leave object boundaries intact.
special = '}"id": { "id":'
requests << JSON.generate(id: special, source: { fields: { special => types.first.first } },
                          target: { fields: { special => types.first.first } })
expected << { id: special, ok: true, failed: [] }

input = (bad.map(&:first) + requests).join("\n")
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
out, err, status = Open3.capture3(bin, stdin_data: input)
abort err unless status.success?
lines = out.lines.map { |line| JSON.parse(line, symbolize_names: true) }
bad.each do |request, id|
  result = lines.shift
  next if result&.keys&.sort == %i[error id] && result[:id] == id && result[:error].is_a?(String)

  abort "Input #{request.inspect}: expected an error with id #{id.inspect}, got #{result.inspect}"
end
expected.each_with_index do |want, index|
  got = lines.shift
  abort "#{requests[index]}: expected #{want.inspect}, got #{got.inspect}" unless got == want
end
abort "Unexpected extra output" unless lines.empty?
puts "Passed #{expected.size} substitutions and #{bad.size} input errors."
