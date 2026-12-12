# frozen_string_literal: true

# Exercise the same method with two concrete indices under one signature.
require_relative "../../script/tuple_store"

source = File.read(File.join(__dir__, "cart.rb"))
sig = File.read(File.join(__dir__, "cart.rbs"))
checker = ->(body, contract, caller_type) { TupleStore.check("Cart#change", body, contract, caller_type) }
first = checker.call(source, sig, "[Integer]")
abort first.inspect unless first[:status] == "caller_write" && first[:witness] == { value: "" }
wide = sig.sub("[Integer | String]", "[Integer | String, Integer | String]")
caller_type = "[Integer, String]"
[0, 1].each do |index|
  code = source.sub("amount[0] =", "amount[#{index}] =")
  row = checker.call(code, wide, caller_type)
  expected = index.zero? ? "caller_write" : "preserved"
  abort row.inspect unless row[:status] == expected && row[:index] == index
  shop = Module.new
  shop.module_eval(code)
  values = [0, "old"]
  shop::Cart.new.change(values, first.fetch(:witness).fetch(:value))
  abort values.inspect unless values == (index.zero? ? ["", "old"] : [0, ""])
end
invalid = checker.call(source, sig.sub("Integer | String", "Integer"), "[Integer]")
abort invalid.inspect unless invalid[:status] == "declared_write"
mismatch = checker.call(source, sig, "[Integer?]")
abort mismatch.inspect unless mismatch[:status] == "read" && mismatch[:witness] == { tuple: [nil] }
bad = ["amount[-1] = text", "amount[1] = text", "amount[text] = text", "amount[0] = amount",
       "text[0] = text", "amount[0] ||= text", "amount[0] = text; amount.clear", "amount.clear",
       "amount[0] = text if text", "amount[0] = text rescue nil"]
bad.each do |expression|
  checker.call(source.sub("amount[0] = text", expression), sig, "[Integer]")
  abort "unexpected store: #{expression}"
rescue ArgumentError
  next
end
puts "Checked five direct store cases and rejected #{bad.size} unsupported bodies."

# Only the domain actually forwarded at this call constrains its write.
forward = ->(body, contract) { TupleStore.from_caller("Cart#total", body, contract) }
result = forward.call(source, sig)
abort result.inspect unless result[:method] == "Cart#change" && result[:line] == 11 &&
                            result[:status] == "caller_write" && result[:witness] == first[:witness]
narrow = sig.sub("String) -> void", "Integer | String) -> void").sub("String) -> Integer", "Integer) -> Integer")
abort unless forward.call(source, narrow)[:status] == "preserved"
abort unless checker.call(source, narrow, "[Integer]")[:status] == "caller_write"
abort unless forward.call(source, sig.sub("String) -> Integer", "Integer) -> Integer"))[:status] == "value_argument"
reversed = source.sub("total(amount, text)", "total(text, amount)")
reordered = narrow.sub("total: ([Integer], Integer)", "total: (Integer, [Integer])")
abort unless forward.call(reversed, reordered)[:status] == "preserved"
# Execute only the trusted fixture, checking both sides of the prediction.
shop = Module.new
shop.module_eval(source)
cart = shop::Cart.new
abort unless cart.total([0], 3) == 2
begin
  cart.total([0], result.fetch(:witness).fetch(:value))
  abort "expected the witnessed failure"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver == ""
end
calls = ["amount.clear; change(amount, text)", "change(amount, amount)", "other.change(amount, text)",
         "change(amount, text) {}", "change(amount, text.to_s)", "change(*amount)", "total(amount, text)"]
calls.each do |call|
  forward.call(source.sub("    change(amount, text)", "    #{call}"), sig)
  abort "unexpected call: #{call}"
rescue ArgumentError
  next
end
puts "Replayed the forwarded witness and a safe integer. Rejected #{calls.size} unsupported calls."
