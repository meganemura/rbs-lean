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

require_relative "../../script/arithmetic"

source = File.read(File.join(root, "lib/pricing.rb"))
cases = names.map { [_1, source, signature] }
report = Arithmetic.compare(*cases)
witness = report.dig(:check, "witness")
expected = { "positional" => 0, "keyword" => { "name" => "tax", "value" => 1 }, "before" => 1, "after" => 0 }
abort report.inspect unless report.fetch(:status) == "different" && witness == expected
[Invoice.new, Estimate.new].zip(names, %w[before after]).each do |receiver, selector, side|
  _, fn = CallShape.parse(signature, selector)
  kw = witness.fetch("keyword")
  actual = receiver.payable(witness.fetch("positional"), **{ kw.fetch("name").to_sym => kw.fetch("value") })
  abort witness.inspect unless actual == witness.fetch(side) && ShapeReplay.arguments(fn, witness) &&
                               ShapeReplay.runtime.value(actual, fn.return_type)
end
puts "Arithmetic: Lean distinguished the two checked implementations at payable(0, tax: 1), CRuby returned 1 and 0."

require_relative "../../script/piecewise"

selector = "Discount#price"
original = Piecewise.check(selector, source, signature)
abort original.inspect unless original.fetch(:nil_signs) == ["negative"] && original.fetch(:nonnegative_safe)
abort original.inspect unless original.dig(:sha256, :ruby) == Digest::SHA256.file(File.join(root, "lib/pricing.rb")).hexdigest
client = Discount.new
target = "return nil if amount < 0"
abort "expected a unique negative check" unless source.scan(target).size == 1
[
  ["return nil if amount <= 0", 0, 0, nil],
  ["return 0 if amount < 0", -1, nil, 0]
].each do |replacement, n, old, updated|
  changed = source.sub(target, replacement)
  report = Piecewise.check(selector, source, signature, changed, signature)
  w = report.dig(:check, "witness")
  abort report.inspect unless w == { "amount" => n, "before" => old, "after" => updated }
  env = Module.new
  env.module_eval(changed)
  actual = [client, env::Discount.new].map { _1.price(w.fetch("amount")) }
  abort actual.inspect unless actual == w.values_at("before", "after")
end
puts "Discount: exactly the negative inputs return nil. Replayed changes at 0 and -1 on the shop method."

require_relative "../../script/guarded_price"

probe, probe_sig, extra, extra_sig = %w[probe.rb probe.rbs price.rb price.rbs].map do |file|
  File.read(File.join(__dir__, "guarded", file))
end
base_only = GuardedPrice.check(probe, probe_sig, source, signature)
abort base_only.inspect unless base_only[:status] == "safe" && base_only[:methods].one?
# Append only the fixture subclass to the real shop files.
extended = [source, signature].zip([extra, extra_sig]).map do |body, template|
  _, marker, child = template.partition("class Seasonal")
  abort "missing override" if marker.empty?
  body + "\n" + marker + child
end
report = GuardedPrice.check(probe, probe_sig, *extended)
w = report.fetch(:witness)
abort report.inspect unless w == { selector: "Seasonal#price", amount: 0, result: nil }
strict = GuardedPrice.check(probe.sub("n < 0", "n <= 0"), probe_sig, *extended)
abort strict.inspect unless strict[:status] == "safe"
env = Module.new
env.module_eval(extended.first + probe)
client = env::Probe.new
abort "expected zero" unless client.run(env::Discount.new, w.fetch(:amount)).zero?
begin
  client.run(env::Seasonal.new, w.fetch(:amount))
  abort "expected bit_length on nil"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver.nil?
end
puts "Guarded shop: base passed, adding Seasonal broke the call at zero, positive guard passed."

saved, rebound, copies_sig = %w[saved.rb rebound.rb copies.rbs].map do |file|
  File.read(File.join(__dir__, "guarded", file))
end
kept = GuardedPrice.check(saved, copies_sig, source, signature)
stale = GuardedPrice.check(rebound, copies_sig, source, signature)
abort kept.inspect unless kept[:status] == "safe"
w = stale.fetch(:witness)
abort stale.inspect unless w == { selector: "Discount#price", amount: -1, result: nil, inputs: { n: 0, other: -1 } }
clients = [saved, rebound].map do |text|
  env = Module.new
  env.module_eval(text)
  env::Probe.new
end
n, other = w.fetch(:inputs).values_at(:n, :other)
clients.each do |probe|
  abort "equal inputs should agree" unless probe.run(Discount.new, n, n).zero?
end
abort "expected saved value" unless clients.first.run(Discount.new, n, other).zero?
begin
  clients.last.run(Discount.new, n, other)
  abort "expected a missing method on nil"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver.nil?
end
puts "Guarded shop copies: n=0 and other=-1, saved succeeded and rebound failed. Equal inputs agreed."

keep, move, receivers, special, special_sig = %w[
  saved_receiver.rb rebound_receiver.rb receivers.rbs special.rb special.rbs
].map { File.read(File.join(__dir__, "guarded", _1)) }
files = [source + "\n" + special, signature + "\n" + special_sig]
reports = [keep, move].map { GuardedPrice.check(_1, receivers, *files) }
abort reports.inspect unless reports.first[:status] == "safe" &&
  reports.last[:witness] == { selector: "Special#price", inputs: { n: 0 }, amount: 0, result: nil }
[keep, move].each_with_index do |text, i|
  env = Module.new
  env.module_eval(special + text)
  value = begin
    env::Probe.new.run(Discount.new, env::Special.new, 0)
  rescue NoMethodError => e
    raise unless e.name == :bit_length && e.receiver.nil?
    :nil_result
  end
  abort reports.inspect unless value == [0, :nil_result][i]
end
puts "Guarded shop receivers: Discount and Special declare the same price signature and disagree at zero."

leaf, leaf_sig, leaf_client = %w[holiday.rb holiday.rbs holiday_probe.rbs].map do |file|
  File.read(File.join(__dir__, "guarded", file))
end
holiday = [extended.first + leaf, extended.last + leaf_sig]
report = GuardedPrice.check(probe, leaf_client, *holiday)
w = report.fetch(:witness)
abort report.inspect unless w == { receiver: "Holiday", selector: "Seasonal#price", amount: 0, result: nil }
env = Module.new
env.module_eval(holiday.first + probe)
abort report.inspect unless env::Holiday.instance_method(:price).owner == env::Seasonal
begin
  env::Probe.new.run(env::Holiday.new, w.fetch(:amount))
  abort "expected inherited method to return nil"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver.nil?
end
puts "Guarded shop inheritance: Holiday inherited Seasonal#price and failed at zero."
