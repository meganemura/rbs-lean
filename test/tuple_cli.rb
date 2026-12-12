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

# Compare final arrays and delivered arguments. Exhaustive binary inputs
# distinguish any two origins, even when several writes hit the same slot.
def observe_effect(effect, input)
  array = input[0...-1]
  effect.fetch(:writes).each { |i| array[i] = input.last }
  { "array" => array, "argument" => array.fetch(effect.fetch(:read)) }
end

edits = []
(1..3).each do |n|
  positions = (0...n).to_a
  writes = positions.map { [_1] } + positions.product(positions)
  effects = writes.product(positions).map { |list, i| { writes: list, read: i } }
  effects.product(effects).each do |before, after|
    edits << { id: edits.size.to_s, source: [slots.first] * n, before:, after: }
  end
end
edits.zip(oracle(edits, "--tuple-edit")).each do |edit, answer|
  n = edit.fetch(:source).length
  a, b = edit.values_at(:before, :after)
  same = [0, 1].repeated_permutation(n + 1).all? { |xs| observe_effect(a, xs) == observe_effect(b, xs) }
  abort answer.inspect unless answer.fetch("ok") == same
  next if same
  tags = (0..n).to_a
  expected = { "before" => observe_effect(a, tags), "after" => observe_effect(b, tags) }
  abort answer.inspect unless answer.fetch("witness") == expected && answer.fetch("failed") == ["origins"]
end
valid = edits.first
invalid = [{ writes: [], read: 0 }, { writes: [0], read: 1 }, { writes: [-1], read: 0 },
           { writes: [1], read: 0 }, { writes: [0], read: 0, extra: true }].map { valid.merge(after: _1) }
input = (invalid + [valid]).map { JSON.generate(_1) + "\n" }.join
output, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--tuple-edit", stdin_data: input)
answers = output.lines.map { JSON.parse(_1) }
abort output unless status.success? && answers.size == invalid.size + 1 &&
                    answers.pop.fetch("ok") && answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{edits.size} tuple edits and #{invalid.size} invalid requests."

# A guard that raises skips the remaining writes and consumer. Compare
# both execution paths when nil is admitted by the caller.
operations = edits.select { _1[:source].size == 2 }
guarded = operations.flat_map do |edit|
  [true, false].product([true, false], [true, false]).map do |nullable, early_a, early_b|
    guard = ->(op, early) { op.merge(prior: early ? op[:writes][0...-1] : op[:writes]) }
    edit.merge(nullable:, before: guard.call(edit[:before], early_a), after: guard.call(edit[:after], early_b))
  end
end
guarded.each_with_index { |edit, i| edit[:id] = i.to_s }
guarded.zip(oracle(guarded, "--tuple-edit")).each do |edit, row|
  a, b = edit.values_at(:before, :after)
  observe = lambda do |effect, value|
    array = [0, 1]
    events = []
    effect.fetch(:writes).each_with_index do |i, position|
      raise ArgumentError if value.nil? && position == effect.fetch(:prior).length
      events << i
      array[i] = value
    end
    raise ArgumentError if value.nil?
    [events, array, :delivered, array.fetch(effect.fetch(:read))]
  rescue ArgumentError
    [events, array, :raised]
  end
  inputs = edit[:nullable] ? [nil, 2] : [2]
  expected = inputs.all? { |v| observe.call(a, v) == observe.call(b, v) }
  abort row.inspect unless expected == row.fetch("ok")
  if row.fetch("failed") == ["exception_prefix"]
    abort row.inspect unless edit[:nullable] && row.fetch("witness") == { "before" => a[:prior], "after" => b[:prior] }
  end
end
valid = guarded.first
invalid = [valid.merge(nullable: 1), valid.except(:nullable), valid.merge(before: valid[:before].except(:prior)),
           valid.merge(before: valid[:before].merge(prior: [1]))]
input = (invalid + [valid]).map { JSON.generate(_1) + "\n" }.join
output, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--tuple-edit", stdin_data: input)
answers = output.lines.map { JSON.parse(_1) }
abort output unless status.success? && answers.size == invalid.size + 1 &&
                    answers.pop.fetch("ok") && answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{guarded.size} guarded tuple edits and #{invalid.size} invalid requests."
