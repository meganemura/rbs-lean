# frozen_string_literal: true

require_relative "../../script/arithmetic"

CONTRACT = "class Price\n  def total: (Integer, ?tax: Integer?) -> Integer\nend\n"
BODY = "amount + (tax || 0)"

def source(expression, fallback)
  <<~CODE
    class Price
      def total(amount, tax: #{fallback.inspect})
        #{expression}
      end
    end
  CODE
end

# Execute only the test's own fixed programs.
def price(code)
  env = Module.new
  env.module_eval(code)
  env::Price.new
end

def compare(left, right, kind)
  inputs = [left, right].map { ["Price#total", _1, CONTRACT] }
  result = Arithmetic.compare(*inputs)
  abort result.inspect unless result.fetch(:status) == (kind ? "different" : "equivalent")
  a, b = [left, right].map { price(_1) }
  if kind
    w = result.dig(:check, "witness")
    kwargs = {}
    kwargs[:tax] = w.fetch("keyword").fetch("value") if w.key?("keyword")
    abort w.inspect unless [w.fetch("positional"), kwargs] == kind
    actual = [a, b].map { _1.total(w.fetch("positional"), **kwargs) }
    abort w.inspect unless actual.uniq.size == 2 && actual == w.values_at("before", "after")
  else
    [-10**55, -1, 0, 30].product([{}, { tax: nil }, { tax: 0 }, { tax: -4 }, { tax: 10**60 }]).each do |n, kw|
      abort result.inspect unless a.total(n, **kw) == b.total(n, **kw)
    end
  end
end

invoice = source(BODY, nil)
compare(invoice, source("(tax || 0) + amount", 0), nil)
compare(invoice, source("((amount + 10) + (tax || 0)) + -10", nil), nil)
compare(invoice, source(BODY, -7), [0, {}])
compare(source(BODY, 0), source("amount + (tax || 5)", 0), [0, { tax: nil }])
compare(source("3", 3), source("tax || 3", 3), [0, { tax: 0 }])
compare(source("amount", nil), source("0", nil), [1, { tax: 0 }])
compare(invoice, source("amount", nil), [0, { tax: 1 }])

def reject(code, sig)
  Arithmetic.parse("Price#total", code, sig)
  abort "accepted unsupported source: #{code}\n#{sig}"
rescue ArgumentError
  nil
end

expressions = ["tax", "amount + tax", "amount * 2", "amount + bump", "amount || 1", "tax || amount",
               "tax || nil", "tax or 1", "amount = 1", "amount; 0", "amount.+(1)", "amount&.+(1)",
               "amount + (touch; 0)", "if tax then tax else 0 end", "1.5"]
expressions.each { reject(source(_1, nil), CONTRACT) }
invalid = [
  invoice.sub("tax: nil", "tax: default"), invoice.sub("tax: nil", "other: nil"),
  invoice.sub("tax: nil", "tax:"), invoice.sub("amount, tax:", "amount = 0, tax:"),
  invoice.sub("def total", "def self.total"), invoice + invoice, invoice.sub("class Price", "class Price < Parent"),
  invoice.sub("  def total", "  include Extra\n  def total"),
  invoice.sub("  def total", "  def total; end\n  def total"),
  invoice + "class Integer\n  def +(x); x; end\nend\n"
]
invalid.each { reject(_1, CONTRACT) }
bad_types = [
  CONTRACT.sub("(Integer", "(?Integer"), CONTRACT.sub("?tax:", "tax:"),
  CONTRACT.sub("Integer?", "Integer"), CONTRACT.sub("tax:", "rate:"),
  CONTRACT.sub("-> Integer", "-> Integer?"), CONTRACT.sub("Integer,", "String,")
]
bad_types.each { reject(invoice, _1) }
begin
  Arithmetic.compare(["Price#total", invoice, CONTRACT],
                     ["Price#total", invoice.gsub("tax", "rate"), CONTRACT.sub("tax", "rate")])
  abort "accepted two different keyword labels"
rescue ArgumentError
  nil
end
puts "Arithmetic: replayed five kinds of witnesses, 40 equivalence examples, rejected #{expressions.size + invalid.size + bad_types.size + 1} unsupported inputs."

saved = source("fee = tax || 0\n    amount + fee", nil)
compare(invoice, saved, nil)
compare(saved, source("(tax || 0) + amount", nil), nil)
twice = source("saved = amount + (tax || 4)\n    saved + saved", 1)
expanded = source("(amount + (tax || 4)) + (amount + (tax || 4))", 1)
compare(twice, expanded, nil)
compare(saved, saved.sub("tax || 0", "tax || 1"), [0, {}])
compare(saved, saved.sub("amount + fee", "amount + amount"), [1, { tax: 0 }])
shape = Arithmetic.parse("Price#total", saved, CONTRACT)
abort shape.inspect unless shape.fetch(:computation) == { default: nil, let: { or: 0 }, body: ["+", "amount", "local"] }

bad_locals = [
  "amount = tax || 0\n    amount + amount", "tax = 1\n    amount + (tax || 0)",
  "fee = fee\n    amount + fee", "fee = tax\n    amount + fee",
  "fee = compute()\n    amount + fee", "fee = 0\n    fee = 1\n    fee",
  "fee = amount\n    amount = 2\n    fee", "fee = 1\n    amount + unknown",
  "fee ||= 0\n    fee", "fee = (amount = 1)\n    fee", "fee = 1\n    fee += 1",
  "fee = tax || 0\n    fee + (tax = 1)"
]
bad_locals.each { reject(source(_1, nil), CONTRACT) }
puts "Arithmetic locals: checked 60 equal-result pairs, two counterexamples and #{bad_locals.size} unsupported bindings."
