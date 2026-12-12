# frozen_string_literal: true

# Exhaustively classify small products independently of the Lean recursion.
require_relative "../script/matrix"

atoms = ["Integer", "String", ["Integer", "String"], [{ literal: 4 }], [{ literal: "雪" }]]
slots = atoms.product([false, true]).map { |type, nullable| { required: true, nullable:, type: } }
shapes = [[]] + slots.map { [_1] } + slots.product(slots)
values = [nil, 4, 5, "雪", "x"]

def matches?(shape, tuple)
  shape.length == tuple.length && shape.zip(tuple).all? do |domain, v|
    next domain[:nullable] if v.nil?
    Array(domain[:type]).any? { |t| t.is_a?(Hash) ? t[:literal] == v : t == v.class.name }
  end
end

samples = shapes.to_h do |shape|
  [shape, values.repeated_permutation(shape.size).select { |tuple| matches?(shape, tuple) }]
end
cases = matrix(shapes, "shape").flat_map do |c|
  %w[read shared].map { |access| c.merge(access:, id: "#{c[:id]}_#{access}") }
end
results = oracle(cases, "--tuple")
cases.zip(results).each do |c, row|
  source, target, access = c.values_at(:source, :target, :access)
  a = samples.fetch(source)
  b = samples.fetch(target)
  expected = if !(a - b).empty?
               ["read"]
             elsif access == "shared" && !(b - a).empty?
               ["write"]
             else
               []
             end
  abort "#{c} #{row}" unless row["ok"] == expected.empty? && row["failed"] == expected
  if expected.empty?
    abort row.inspect if row.key?("witness")
    next
  end
  w = row.fetch("witness")
  if expected == ["read"]
    abort row.inspect unless matches?(source, w) && !matches?(target, w)
  else
    xs = w.fetch("before")
    i = w.fetch("index")
    abort row.inspect unless i.between?(0, xs.size - 1) && matches?(source, xs) && matches?(target, xs)
    # The same reported write must invalidate any source tuple.
    (a + [xs]).each do |original|
      changed = original.dup
      changed[i] = w.fetch("value")
      abort row.inspect unless matches?(target, changed) && !matches?(source, changed)
    end
  end
end

base = cases.first
bad = [base.except(:access), base.merge(access: "other"), base.merge(extra: nil), base.merge(source: {}),
       base.merge(target: [nil]), base.merge(target: [slots.first.except(:type)]),
       base.merge(source: [slots.first.merge(required: false)]), base.merge(source: [slots.first.merge(type: [])])]
input = bad.map { JSON.generate(_1) + "\n" }.join
output, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--tuple", stdin_data: input)
rows = output.lines.map { JSON.parse(_1) }
abort "invalid input accepted" unless status.success? && rows.size == bad.size &&
                                      rows.all? { _1.keys.sort == %w[error id] && _1["id"] == base[:id] }
puts "Passed #{cases.size} tuple comparisons and #{bad.size} invalid requests."
