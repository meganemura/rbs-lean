# frozen_string_literal: true

require "json"
require "open3"

# One observation per equivalence class induced by the literals, plus
# independent integer and string representatives and an explicit nil.
probes = [nil, 3, 91, "雪", "other"]
types = ["Integer", "String", ["Integer", "String"], [{ literal: 3 }], [{ literal: "雪" }]].flat_map do |type|
  [false, true].map { |nullable| { required: true, nullable:, type: } }
end

def admits?(type, v)
  return type.fetch(:nullable) if v.nil?
  Array(type.fetch(:type)).any? { |t| t.is_a?(Hash) ? t[:literal] == v : t == v.class.name }
end

def accepts?(method, x)
  method.any? { |clause| admits?(clause[:argument], x) }
end

def permits?(method, x, y)
  method.any? { |clause| admits?(clause[:argument], x) && admits?(clause[:result], y) }
end

def compatible?(source, target, probes)
  probes.all? do |x|
    !accepts?(target, x) || (accepts?(source, x) && probes.all? do |y|
      !permits?(source, x, y) || permits?(target, x, y)
    end)
  end
end

def valid_failure?(source, target, row)
  witness = row.fetch(:witness)
  x = witness.fetch(:argument)
  return false unless accepts?(target, x)

  case row.fetch(:failed)
  when ["argument"] then witness.size == 1 && !accepts?(source, x)
  when ["result"]
    y = witness.fetch(:result)
    witness.size == 2 && permits?(source, x, y) && !permits?(target, x, y)
  end
end

# Generate correlated, swapped and overlapping alternatives.
clause = ->(x, y) { { argument: types.fetch(x), result: types.fetch(y) } }
methods = types.each_index.to_a.product([0, 2, 5, 8]).map { |i, j| [clause.call(i, j)] }
methods.concat([[0, 0, 2, 2], [0, 2, 2, 0], [0, 0, 6, 8], [6, 8, 0, 0],
                [2, 0, 8, 2], [3, 6, 1, 8], [6, 2, 8, 0], [7, 7, 9, 9]].map do |i, j, k, l|
  [clause.call(i, j), clause.call(k, l)]
end)
cases = methods.product(methods).map.with_index { |(source, target), i| { id: "m#{i}", source:, target: } }
base = cases.first
first = base[:source].first
bad = [
  base.merge(source: []), base.merge(target: []), base.merge(target: [nil]),
  base.merge(source: [first.except(:argument)]), base.merge(target: [first.merge(extra: 1)]),
  base.merge(source: [first.merge(argument: first[:argument].merge(required: false))]),
  base.merge(target: [first.merge(result: first[:result].merge(type: "untyped"))]),
  base.merge(target: [first, {}]), base.merge(extra: "unexpected")
].map { JSON.generate(_1) }
bad << JSON.generate(base).sub('"argument":', '"argum\u0065nt":{},"argument":')
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
input = (bad + cases.map { JSON.generate(_1) }).join("\n")
out, err, status = Open3.capture3(bin, "--method", stdin_data: input)
abort err unless status.success?
rows = out.lines.map { JSON.parse(_1, symbolize_names: true) }
bad.each do |line|
  row = rows.shift
  abort "#{line}: #{row}" unless row.keys.sort == %i[error id] && row[:id] == base[:id] && row[:error].is_a?(String)
end
abort "wrong response count" unless rows.size == cases.size
cases.zip(rows).each do |request, row|
  id, source, target = request.values_at(:id, :source, :target)
  expected = compatible?(source, target, probes)
  abort "#{request}: #{row}" unless row[:id] == id && row[:ok] == expected &&
                                    (expected ? row == { id:, ok: true, failed: [] } : valid_failure?(source, target, row))
end
puts "Passed #{cases.size} method substitutions and #{bad.size} input errors."
