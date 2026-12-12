# frozen_string_literal: true

# This integration test loads the trusted fixture from the specified checkout.
require_relative "shape_replay"

root = File.join(File.realpath(ARGV.fetch(0)), "test/fixtures/shop")
signature = File.read(File.join(root, "sig/pricing.rbs"))
require File.join(root, "lib/pricing")

names = ["Invoice#payable", "Estimate#payable"]
names.permutation do |replacement, required|
  report = CallShape.check(replacement, signature, signature, original: required)
  abort report.inspect unless report.fetch(:status) == "substitutable"
end
# Identical admitted calls and promised return types need not compute
# identical results. Exercise actual calls with the tax absent, nil or 20.
calls = [{}, { tax: nil }, { tax: 20 }]
answers = [Invoice.new, Estimate.new].zip(names).map do |receiver, selector|
  _, function = CallShape.parse(signature, selector)
  calls.map do |kwargs|
    value = receiver.payable(200, **kwargs)
    witness = { "positional" => 200 }
    witness["keyword"] = { "name" => "tax", "value" => kwargs[:tax] } if kwargs.key?(:tax)
    abort "unexpected rejection" unless ShapeReplay.arguments(function, witness) &&
                                        ShapeReplay.runtime.value(value, function.return_type)
    value
  end
end
abort answers.inspect unless answers == [[200, 200, 220], [200, 200, 200]]

# Mutate only Invoice's declaration and replay each witness on the old method.
invoice = "Invoice#payable"
[
  ["tax: Integer?", "keyword_required"],
  ["?tax: Integer", "keyword_nil"],
  ["?fee: Integer?", "keyword_name"]
].each do |param, reason|
  candidate = signature.sub("?tax: Integer?", param)
  w = ShapeReplay.compare(invoice, candidate, signature, reason)
  kwargs = w.key?("keyword") ? { tax: w.fetch("keyword").fetch("value") } : {}
  abort w.inspect unless Invoice.new.payable(w.fetch("positional"), **kwargs).is_a?(Integer)
end
puts "Pricing: both signatures substitute, payable(200, tax: 20) returned 220 vs 200. Replayed three signature changes."
