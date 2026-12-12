# frozen_string_literal: true

require_relative "../script/matrix"

def evaluate(term, n)
  case term
  when Integer, nil then term
  when "amount" then n
  when Array then evaluate(term[1], n) + evaluate(term[2], n)
  else abort term.inspect
  end
end

def run(method, n)
  method.fetch(:guards).each do |guard|
    return evaluate(guard.fetch(:result), n) if n.public_send(guard.fetch(:test), 0)
  end
  evaluate(method.fetch(:last), n)
end

def profile(method)
  signs = { "negative" => -100, "zero" => 0, "positive" => 100 }
  nils = signs.select { |_, n| run(method, n).nil? }.keys
  { "nil_signs" => nils, "nonnegative_safe" => (nils - ["negative"]).empty? }
end

terms = [nil, "amount", 0, ["+", "amount", 1], ["+", "amount", "amount"]]
methods = terms.map { |last| { guards: [], last: } }
%w[< <= == != >= >].product(terms).each do |test, result|
  guard = { test:, result: }
  methods << { guards: [guard], last: 0 }
  methods << { guards: [guard, { test: ">=", result: nil }], last: "amount" }
  methods << { guards: [{ test: "<=", result: nil }, guard], last: ["+", -1, 10**45] }
end
inputs = [-10**50, -3, -2, -1, 0, 1, 2, 7, 10**50]
outputs = methods.to_h { |m| [m, inputs.map { run(m, _1) }] }
profiles = methods.to_h { |m| [m, profile(m)] }
points = {}
methods.each_slice(10) do |part|
  rows = part.product(methods).map.with_index { |(before, after), i| { id: i.to_s, before:, after: } }
  oracle(rows, "--piecewise").zip(rows).each do |row, request|
    before, after = request.values_at(:before, :after)
    equal = outputs.fetch(before) == outputs.fetch(after)
    abort [row, request].inspect unless row.fetch("ok") == equal &&
                                        row.fetch("before") == profiles.fetch(before) &&
                                        row.fetch("after") == profiles.fetch(after)
    if equal
      abort row.inspect unless row.fetch("failed").empty? && !row.key?("witness")
      next
    end
    w = row.fetch("witness")
    n = w.fetch("amount")
    points[n] = true
    actual = [run(before, n), run(after, n)]
    abort row.inspect unless row.fetch("failed") == ["result"] && actual.uniq.size == 2 &&
                             actual == [w.fetch("before"), w.fetch("after")]
  end
end
abort points.inspect unless points.keys.sort == [-2, -1, 0, 1, 2]
base = { id: "recover", before: methods.first, after: methods.first }
bad = [
  {}, { guards: [], last: true }, { guards: [], last: { or: 0 } }, { guards: [], last: ["+", "amount", { or: 1 }] },
  { guards: [], last: "local" }, { guards: [], last: 0, extra: 1 }, { guards: nil, last: nil },
  { guards: [{ test: "==", result: 1, extra: 0 }], last: nil }, { guards: [{ test: ">" }], last: 0 },
  { guards: [{ test: "==", result: false }], last: 0 }, { guards: [{ test: "===", result: nil }], last: 0 }
]
payload = (bad.map { base.merge(before: _1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--piecewise", stdin_data: payload)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == bad.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{methods.size**2} piecewise comparisons, all five inputs and #{bad.size} invalid requests."
