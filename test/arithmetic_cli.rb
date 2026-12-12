# frozen_string_literal: true

require_relative "../script/matrix"

def evaluate(term, n, tax, saved = nil)
  case term
  when Integer then term
  when "amount" then n
  when "local" then saved || abort("unbound local")
  when Hash then tax || term.fetch(:or)
  when Array then evaluate(term[1], n, tax, saved) + evaluate(term[2], n, tax, saved)
  else abort term.inspect
  end
end

def run(method, n, tax)
  value = tax == :omitted ? method.fetch(:default) : tax
  saved = evaluate(method.fetch(:let), n, value) if method.key?(:let)
  evaluate(method.fetch(:body), n, value, saved)
end

large = 10**45
terms = [0, "amount", -7, large, { or: 5 }, { or: 0 }, { or: -large }]
terms += terms.first(4).product(terms.last(3)).map { |a, b| ["+", a, b] }
terms += [["+", { or: 0 }, "amount"], ["+", "amount", ["+", "amount", 0]],
          ["+", ["+", -3, "amount"], ["+", { or: 5 }, 3]]]
methods = terms.product([nil, 0, -3, large]).map { |body, fallback| { body:, default: fallback } }
locals = [
  [{ or: 0 }, ["+", "amount", "local"]],
  [["+", "amount", { or: 9 }], "local"],
  ["amount", ["+", "local", "local"]],
  [-large, ["+", ["+", "amount", "local"], large]],
  [{ or: -1 }, 0]
]
locals.product([nil, 0, -3, large]).each do |(init, body), fallback|
  methods << { body:, default: fallback, let: init }
end
probes = [-large, -3, 0, 1, 7].product([:omitted, nil, -9, 0, 1, large])
results = methods.to_h { |m| [m, probes.map { |n, t| run(m, n, t) }] }
observations = {}
methods.each_slice(15) do |part|
  rows = part.product(methods).map.with_index { |(before, after), i| { id: i.to_s, name: "tax", before:, after: } }
  oracle(rows, "--arithmetic").zip(rows).each do |answer, req|
    a, b = req.values_at(:before, :after)
    same = results.fetch(a) == results.fetch(b)
    abort [req, answer].inspect unless answer.fetch("ok") == same
    if same
      abort answer.inspect unless answer.fetch("failed").empty? && !answer.key?("witness")
      next
    end
    w = answer.fetch("witness")
    price = w.fetch("positional")
    keyword = w.fetch("keyword", { "name" => "tax", "value" => :omitted })
    tax = keyword.fetch("value")
    observations[[price, tax]] = true
    expected = [run(a, price, tax), run(b, price, tax)]
    abort [req, answer].inspect unless keyword.fetch("name") == "tax" && expected.uniq.size == 2 &&
                                      w.values_at("before", "after") == expected && answer.fetch("failed") == ["result"]
  end
end
expected = [[0, :omitted], [0, nil], [0, 0], [1, 0], [0, 1]]
abort observations.inspect unless observations.keys.sort_by(&:inspect) == expected.sort_by(&:inspect)

base = { id: "recover", name: "tax", before: methods.first, after: methods.first }
bad = [nil, true, "tax", 1.5, {}, { or: nil }, { or: 1, name: "x" }, ["+"], ["+", 0], ["+", 0, 1, 2], ["*", 0, 1]]
invalid = bad.map { |term| { after: { default: nil, body: term } } }
invalid += [{ name: "" }, { before: {} }, { before: { default: false, body: 0 } }, { other: 2 }]
invalid += [
  { before: { default: nil, body: "local" } },
  { before: { default: nil, let: "local", body: "local" } },
  { before: { default: nil, let: ["+", "amount", "local"], body: "local" } },
  { before: { default: 1, let: 2, body: ["+", "local"] } },
  { before: { default: 1, let: {}, body: "amount" } },
  { before: { default: nil, let: "amount", body: "local", extra: 1 } }
]
payload = (invalid + [{}]).map { JSON.generate(base.merge(_1)) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--arithmetic", stdin_data: payload)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == invalid.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{methods.size**2} arithmetic comparisons, all five witnesses and #{invalid.size} invalid requests."
