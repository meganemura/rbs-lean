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

def permits?(method, x, y, policy)
  matching = method.select { |clause| admits?(clause[:argument], x) }
  matching = matching.take(1) if policy == "first"
  matching.any? { |clause| admits?(clause[:result], y) }
end

def compatible?(source, target, probes, s, t)
  probes.all? do |x|
    !accepts?(target, x) || (accepts?(source, x) && probes.all? do |y|
      !permits?(source, x, y, s) || permits?(target, x, y, t)
    end)
  end
end

def valid_failure?(source, target, row, s, t)
  witness = row.fetch(:witness)
  x = witness.fetch(:argument)
  return false unless accepts?(target, x)

  case row.fetch(:failed)
  when ["argument"] then witness.size == 1 && !accepts?(source, x)
  when ["result"]
    y = witness.fetch(:result)
    witness.size == 2 && permits?(source, x, y, s) && !permits?(target, x, y, t)
  end
end

# Generate correlated, swapped and overlapping alternatives.
clause = ->(x, y) { { argument: types.fetch(x), result: types.fetch(y) } }
methods = types.each_index.to_a.product([0, 2, 5, 8]).map { |i, j| [clause.call(i, j)] }
methods.concat([[0, 0, 2, 2], [0, 2, 2, 0], [0, 0, 6, 8], [6, 8, 0, 0],
                [2, 0, 8, 2], [3, 6, 1, 8], [6, 2, 8, 0], [7, 7, 9, 9]].map do |i, j, k, l|
  [clause.call(i, j), clause.call(k, l)]
end)
policies = %w[union first].repeated_permutation(2).map { |s, t| { source_policy: s, target_policy: t } }
cases = methods.product(methods, [{}, *policies]).map.with_index do |(source, target, options), i|
  { id: "m#{i}", source:, target:, **options }
end
base = cases.first
first = base[:source].first
bad = [
  base.merge(source_policy: "union"), base.merge(target_policy: "first"),
  base.merge(source_policy: "typo", target_policy: "union"),
  base.merge(source_policy: "union", target_policy: nil),
  base.merge(extra: true, target_policy: "first"),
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
  s, t = request.values_at(:source_policy, :target_policy)
  expected = compatible?(source, target, probes, s, t)
  abort "#{request}: #{row}" unless row[:id] == id && row[:ok] == expected &&
                                    (expected ? row == { id:, ok: true, failed: [] } : valid_failure?(source, target, row, s, t))
end
puts "Passed #{cases.size} method substitutions and #{bad.size} input errors."

# The static call rule requires a single alternative that accepts the
# whole argument type. Reuse the domains, overloads and independent values.
def covered?(a, b, probes)
  probes.all? { |v| !admits?(a, v) || admits?(b, v) }
end

calls = methods.product(types, types).map.with_index do |(method, argument, consumer), i|
  { id: "c#{i}", method:, argument:, consumer: }
end
base = calls.first
bad_calls = [
  base.merge(method: []), base.except(:consumer), base.merge(typo: 0),
  base.merge(argument: base[:argument].merge(required: false)),
  base.merge(consumer: base[:consumer].merge(type: [])), base.merge(method: [nil])
]
stream = (bad_calls + calls).map { JSON.generate(_1) }.join("\n")
out, err, status = Open3.capture3(bin, "--static-call", stdin_data: stream)
abort err unless status.success?
rows = out.lines.map { JSON.parse(_1, symbolize_names: true) }
bad_calls.each do |request|
  row = rows.shift
  abort request.inspect unless row.keys.sort == %i[error id] && row[:id] == request[:id] && row[:error].is_a?(String)
end
abort "wrong static call count" unless rows.size == calls.size
calls.zip(rows).each do |request, row|
  id, method, argument, consumer = request.values_at(:id, :method, :argument, :consumer)
  selected = method.index { |clause| covered?(argument, clause[:argument], probes) }
  expected = { id:, selected: }
  if selected.nil?
    expected.merge!(ok: false, failed: ["no_overload"])
  elsif covered?(result = method.fetch(selected).fetch(:result), consumer, probes)
    expected.merge!(ok: true, failed: [])
  else
    y = row.fetch(:witness).fetch(:result)
    abort row.inspect unless admits?(result, y) && !admits?(consumer, y)
    expected.merge!(ok: false, failed: ["result"], witness: { result: y })
  end
  abort "#{request}: #{row} != #{expected}" unless row == expected
end
puts "Passed #{calls.size} static calls and #{bad_calls.size} input errors."

# Check all previously accepted consumers from the test vocabulary.
# Every clause's own result is in this vocabulary, so the old result
# domain itself is always among the requirements we test.
edits = methods.product(types, types).map.with_index do |(method, before, after), i|
  { id: "e#{i}", method:, before:, after: }
end
base = edits.first
bad_edits = [base.except(:before), base.merge(method: []), base.merge(after: nil),
             base.merge(before: base[:before].merge(required: false)), base.merge(extra: true)]
stream = (bad_edits + edits).map { JSON.generate(_1) }.join("\n")
out, err, status = Open3.capture3(bin, "--static-edit", stdin_data: stream)
abort err unless status.success?
rows = out.lines.map { JSON.parse(_1, symbolize_names: true) }
bad_edits.each do |request|
  row = rows.shift
  abort request.inspect unless row.keys.sort == %i[error id] && row[:id] == request[:id] && row[:error].is_a?(String)
end
abort "wrong static edit count" unless rows.size == edits.size
edits.zip(rows).each do |request, row|
  id, method, before, after = request.values_at(:id, :method, :before, :after)
  previous = method.index { |c| covered?(before, c[:argument], probes) }
  selected = previous && method.index { |c| covered?(after, c[:argument], probes) }
  expected = { id:, previous:, selected: }
  if previous.nil?
    expected.merge!(ok: false, failed: ["no_baseline"])
  elsif selected.nil?
    expected.merge!(ok: false, failed: ["no_overload"])
  else
    old = method[previous][:result]
    result = method[selected][:result]
    consumers = types.select { |p| covered?(old, p, probes) }
    abort "missing baseline" if consumers.empty?
    if consumers.all? { |p| covered?(result, p, probes) }
      expected.merge!(ok: true, failed: [])
    else
      y = row.fetch(:witness).fetch(:result)
      abort row.inspect unless admits?(result, y) && !admits?(old, y)
      expected.merge!(ok: false, failed: ["result"], witness: { result: y })
    end
  end
  abort "#{request}: #{row} != #{expected}" unless row == expected
end
puts "Passed #{edits.size} static edit checks and #{bad_edits.size} input errors."
