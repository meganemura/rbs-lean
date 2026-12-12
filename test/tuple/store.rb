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

# The first write refines the array at the call without erasing the
# caller's obligation to maintain its own contract.
prepared = source.sub("    change(amount, text)", "    amount[0] = text\n    change(amount, text)")
refined = narrow.sub("[Integer | String]", "[Integer]").sub("total: ([Integer]", "total: ([Integer | String]")
abort unless forward.call(source, refined)[:status] == "read"
safe = forward.call(prepared, refined)
abort safe.inspect unless safe[:status] == "preserved" && safe[:prior_index] == 0 && safe[:line] == 12
shop = Module.new
shop.module_eval(prepared)
abort unless shop::Cart.new.total(["old"], 3) == 2
broken = forward.call(prepared, sig)
abort broken.inspect unless broken[:status] == "prior_write" && broken[:witness] == { value: "" }
# A successful preparation at slot 1 cannot justify a write at slot 0.
two = prepared.sub("    amount[0] = text\n    change", "    amount[1] = text\n    change")
distinct = wide.sub("total: ([Integer]", "total: ([Integer, String]")
row = forward.call(two, distinct)
abort row.inspect unless row[:status] == "caller_write" && row[:prior_index] == 1
shop = Module.new
shop.module_eval(two)
values = [0, "old"]
begin
  shop::Cart.new.total(values, row.fetch(:witness).fetch(:value))
  abort "expected the second store to break the first slot"
rescue NoMethodError => e
  raise unless e.name == :bit_length && values == ["", ""]
end
["amount[1] = text", "text[0] = amount", "amount[0] = 1", "amount[0] = text; amount.clear"].each do |store|
  forward.call(source.sub("    change(amount, text)", "    #{store}; change(amount, text)"), refined)
  abort "unexpected prior store: #{store}"
rescue ArgumentError
  next
end
puts "Checked refinement, prior failure, distinct slots and four unsupported prefixes."

# Save both arguments, overwrite both original names, then call through
# aliases. The saved reference must still point at the mutated array.
copies = source.sub("    change(amount, text)", <<~RUBY.chomp)
  saved = amount
  value = text
  amount = value
  text = saved
  change(text, amount)
RUBY
copies = copies.sub("    amount[0] = text", <<~RUBY.chomp)
  target = amount
  amount = text
  target[0] = amount
RUBY
copies = copies.sub("amount[0].bit_length", "saved[0].bit_length")
via_alias = forward.call(copies, sig)
abort via_alias.inspect unless via_alias[:status] == "caller_write" && via_alias[:positions] == [0, 1]
shop = Module.new
shop.module_eval(copies)
values = [1]
begin
  shop::Cart.new.total(values, via_alias.fetch(:witness).fetch(:value))
  abort "expected a failure through the saved reference"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver == ""
end
abort values.inspect unless values == [""]
# The same origins can have different names before and after the first write.
both = copies.sub("value = text", "value = text\nsaved[0] = value")
safe_alias = forward.call(both, refined)
abort safe_alias.inspect unless safe_alias[:status] == "preserved" && safe_alias[:prior_index] == 0
shop = Module.new
shop.module_eval(both)
values = ["old"]
abort unless shop::Cart.new.total(values, 2) == 2 && values == [2]
[
  copies.sub("text = saved", "text = amount"),
  copies.sub("target = amount", "target = text"),
  copies.sub("saved = amount", "saved = amount.dup"),
  both.sub("saved[0] = value", "value[0] = saved"),
  both.sub("saved[0] = value", "saved[0] = value; saved[0] = value"),
  both.sub("amount = value", "amount = value if text")
].each do |unsupported|
  forward.call(unsupported, refined)
  abort "unexpected alias prefix: #{unsupported}"
rescue ArgumentError
  next
end
puts "Checked caller and callee copies and refused six unsupported binding changes."
reversed_alias = both.sub("total(amount, text)", "total(text, amount)")
reversed_sig = refined.sub("total: ([Integer | String], Integer)", "total: (Integer, [Integer | String])")
row = forward.call(reversed_alias, reversed_sig)
abort row.inspect unless row[:positions] == [1, 0] && row[:status] == "preserved"
shop = Module.new
shop.module_eval(reversed_alias)
values = ["old"]
abort unless shop::Cart.new.total(4, values) == 3 && values == [4]

# A preserved array type need not justify a particular subsequent send.
observe = ->(body, contract) { TupleStore.from_caller("Cart#total", body, contract, observe: true) }
broad = sig.sub("total: ([Integer]", "total: ([Integer | String]")
abort unless forward.call(copies, broad)[:status] == "preserved"
failure = observe.call(copies, broad)
abort failure.inspect unless failure[:status] == "receiver" && failure[:witness] == { value: "" }
abort unless observe.call(both, refined)[:status] == "preserved"
# The observed slot can be independent of both writes.
other = source.sub("amount[0].bit_length", "later = amount\n    later[1].bit_length")
other_sig = wide.sub("total: ([Integer]", "total: ([Integer | String, Integer]")
safe = observe.call(other, other_sig)
abort safe.inspect unless safe[:status] == "preserved" && safe[:read_index] == 1
shop = Module.new
shop.module_eval(other)
abort unless shop::Cart.new.total([1, 8], "") == 4
abort unless observe.call(other, other_sig.sub(", Integer], String)", ", String], String)"))[:status] == "receiver"
# Only the preliminary store hits the final read.
prior_only = other.sub("    change(amount, text)", "    amount[1] = text\n    change(amount, text)")
ints = other_sig.sub("total: ([Integer | String, Integer], String)", "total: ([Integer | String, Integer | String], Integer)").sub("String) -> void", "Integer | String) -> void")
abort unless observe.call(other, ints)[:status] == "receiver"
abort unless observe.call(prior_only, ints)[:status] == "preserved"
cases = [other, prior_only].map do |body|
  scope = Module.new
  scope.module_eval(body)
  scope::Cart.new
end
begin
  cases.first.total([1, ""], 8)
  abort "expected a failure on the untouched second element"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver == ""
end
abort unless cases.last.total([1, ""], 8) == 4
[
  copies.sub("saved[0].bit_length", "amount[0].bit_length"),
  other.sub("later = amount", "later = text"),
  other.sub("later = amount", "amount.clear; later = amount"),
  other.sub("later[1]", "later[2]"),
  other.sub("later[1]", "later[text]"),
  other.sub(".bit_length", "&.bit_length"),
  other.sub(".bit_length", ".bit_length; nil")
].each do |bad_tail|
  observe.call(bad_tail, other_sig)
  abort "unexpected observation: #{bad_tail}"
rescue ArgumentError
  next
end
puts "Checked observed receiver domains and rejected seven unsupported tails."

# Identical writes, different recipients. Resolve the saved receiver
# independently of the updated array and of its static element domain.
publish = File.read(File.join(__dir__, "consume.rb"))
contract = File.read(File.join(__dir__, "consume.rbs"))
consume = ->(src, rbs) { TupleStore.from_caller("Basket#publish", src, rbs, observe: :consumer) }
positive = consume.call(publish, contract)
abort positive.inspect unless positive[:status] == "preserved" && positive[:positions] == [1, 3] &&
                              positive.dig(:consumer, :position) == 0 && positive.dig(:consumer, :selector) == "Text#accept"
changed = publish.sub("saved.accept", "text.accept")
negative = consume.call(changed, contract)
abort negative.inspect unless negative[:status] == "consumer" && negative.dig(:consumer, :position) == 2 &&
                              negative.dig(:consumer, :selector) == "Count#accept" && negative[:witness] == { value: "" }
from, to = negative.dig(:consumer, :parameter_span)
abort negative.inspect unless contract[from...to] == "Integer"
[[], ["--hook"]].each do |flags|
  output, status = Open3.capture2e(RbConfig.ruby, File.join(__dir__, "consumer_replay.rb"), *flags,
                                 stdin_data: JSON.generate(negative.fetch(:witness)))
  abort output unless status.success?
end
[
  [publish.sub("saved.accept", "items.accept"), contract],
  [publish.sub("saved.accept", "value.accept"), contract],
  [publish.sub("saved.accept", "saved&.accept"), contract],
  [publish.sub("later = items", "later = saved"), contract],
  [publish.sub("later[0]", "later[0], 1"), contract],
  [publish, contract.sub("::Text", "Text")],
  [publish, contract.sub("(String) -> void", "(String) -> void | (Integer) -> void")],
  [publish, contract.sub("::Count, ", "")]
].each do |src, rbs|
  consume.call(src, rbs)
  abort "accepted malformed consumer"
rescue ArgumentError
  next
end
puts "CRuby and RBS::Test distinguished the two consumers. Rejected eight unsupported variants."

require_relative "../../script/tuple_edit"

# Equal contracts do not imply equal observations. Both recipients and
# both slots have the same types. Distinguish their identities in CRuby.
equal_types = contract.gsub("[Integer | String]", "[String, String]").sub("::Count", "::Text")
inlined = File.read(File.join(__dir__, "inlined.rb"))
def run_basket(body)
  scope = Module.new
  scope.module_eval(body)
  events = []
  sinks = [:first, :second].map do |name|
    Object.new.tap { |obj| obj.define_singleton_method(:accept) { |s| events << [name, s] } }
  end
  items = ["a", "b"]
  scope::Basket.new.publish(sinks.first, items, sinks.last, "c")
  [items, events]
end
baseline = run_basket(publish)
[
  [inlined, "preserved"],
  [changed, "recipient"],
  [inlined.sub("accept(items[0])", "accept(items[1])"), "origins"],
  [inlined.sub("items[0] =", "items[1] ="), "origins"],
  [inlined.sub("    replace(items, value)", "    items[0] = value\n    replace(items, value)"), "preserved"]
].each do |proposal, expected|
  report = TupleEdit.compare("Basket#publish", publish, proposal, equal_types)
  abort report.inspect unless report[:status] == expected && report[:after][:status] == "preserved"
  actual = run_basket(proposal)
  abort report.inspect unless (actual == baseline) == (expected == "preserved")
  next unless expected == "origins"
  tags = report.dig(:check, "witness", "after")
  abort tags.inspect unless tags.fetch("array").map { %w[a b c].fetch(_1) } == actual.first &&
                            %w[a b c].fetch(tags.fetch("argument")) == actual.last.first.last
end
abort unless TupleEdit.compare("Basket#publish", publish, changed, contract)[:status] == "proposed_contract"
abort unless TupleEdit.compare("Basket#publish", changed, publish, contract)[:status] == "baseline_contract"
puts "Matched five edits in CRuby and distinguished two contract failures."

# Interpose a transparent observer for []= in the controlled programs.
# Log both writes even if the second one leaves the array unchanged.
def write_log(code)
  scope = Module.new
  scope.module_eval(code)
  array = ["a", "b"]
  events = []
  array.define_singleton_method(:[]=) do |index, value|
    events << [index, value]
    super(index, value)
  end
  sink = Object.new
  sink.define_singleton_method(:accept) { |s| events << [:accept, s] }
  scope::Basket.new.publish(sink, array, Object.new, "c")
  events
end
def prepare_slot(code, index)
  code.sub("    replace(items, value)", "    items[#{index}] = value\n    replace(items, value)")
end
two = prepare_slot(inlined, 1)
swapped = prepare_slot(inlined.sub("items[0] =", "items[1] ="), 0)
[[publish, inlined, true], [publish, prepare_slot(inlined, 0), false], [two, swapped, false]].each do |a, b, same|
  result = TupleEdit.compare("Basket#publish", a, b, equal_types, trace: true)
  abort result.inspect unless result.dig(:check, "ok") && result[:same_writes] == same &&
                              result[:status] == (same ? "preserved" : "writes")
  abort result.inspect unless (write_log(a) == write_log(b)) == same
end
puts "Distinguished extra and reordered stores with identical final state and delivered value."

# Same successful path, same exception class, different effects on nil.
early = File.read(File.join(__dir__, "guard.rb"))
late = File.read(File.join(__dir__, "late_guard.rb"))
sig = File.read(File.join(__dir__, "guard.rbs"))
guard = ->(a, b, rbs) { TupleEdit.compare("Basket#publish", a, b, rbs, guarded: true) }
diff = guard.call(early, late, sig)
abort diff.inspect unless diff[:status] == "exception_prefix" && diff[:same_writes] &&
                          diff.dig(:before, :writes_before_raise) == [1] &&
                          diff.dig(:after, :writes_before_raise) == [1, 0]
def run_guard(code, value)
  scope = Module.new
  scope.module_eval(code)
  events = []
  sink = Object.new
  sink.define_singleton_method(:accept) { |s| events << [:accept, s] }
  array = ["a", "b"]
  array.define_singleton_method(:[]=) do |index, argument|
    events << index
    super(index, argument)
  end
  begin
    scope::Basket.new.publish(sink, array, value)
    [array, events, :ok]
  rescue ArgumentError => e
    [array, events, e.class]
  end
end
abort unless run_guard(early, nil) == [["a", nil], [1], ArgumentError]
abort unless run_guard(late, nil) == [[nil, nil], [1, 0], ArgumentError]
[early, late].each do |program|
  abort unless run_guard(program, "c") == [["c", "c"], [1, 0, [:accept, "c"]], :ok]
  abort unless guard.call(program, program, sig)[:status] == "preserved"
end
non_nil = sig.sub("String?) -> void\nend", "String) -> void\nend")
abort unless guard.call(early, late, non_nil)[:status] == "preserved"
narrow = sig.gsub("[String?, String?]", "[String, String?]")
rejected = guard.call(early, late, narrow)
abort rejected.inspect unless rejected[:status] == "proposed_contract" &&
                              rejected.dig(:after, :status) == "declared_write" &&
                              rejected.dig(:after, :witness) == { value: nil }
["value.nil?", "raise ::ArgumentError if items.nil?", "raise ::TypeError if value.nil?",
 "raise ::ArgumentError unless value.nil?", "raise ::ArgumentError if value.nil?; items.clear"].each do |mutation|
  guard.call(early, early.sub("raise ::ArgumentError if value.nil?", mutation), sig)
  abort "accepted unsupported guard: #{mutation}"
rescue ArgumentError
  next
end
puts "Matched early and late nil guards, narrowed domains and five unsupported forms."

# Unwinding masks the difference in the final array, but the receiver
# observes the pending state at the start of the restoration.
protected_body = File.read(File.join(__dir__, "ensure.rb"))
delayed = File.read(File.join(__dir__, "late_ensure.rb"))
unwind = ->(a, b, rbs = sig) { TupleEdit.compare("Basket#publish", a, b, rbs, restore: true) }
abort unless unwind.call(protected_body, delayed)[:status] == "exception_prefix"
abort unless unwind.call(protected_body, delayed, non_nil)[:status] == "preserved"
renamed = protected_body.gsub("saved", "backup")
abort unless unwind.call(protected_body, renamed)[:status] == "preserved"
other_slot = protected_body.sub("saved = items[0]", "saved = items[1]").sub("items[0] = saved", "items[1] = saved")
abort unless unwind.call(protected_body, other_slot)[:status] == "restore_slot"
abort unless run_guard(protected_body, nil) == [["a", nil], [1, 0], ArgumentError]
abort unless run_guard(delayed, nil) == [["a", nil], [1, 0, 0], ArgumentError]
[protected_body, delayed, renamed].each do |code|
  abort unless run_guard(code, "c") == [["a", "c"], [1, 0, [:accept, "c"], 0], :ok]
end
abort unless run_guard(other_slot, "c") == [["c", "b"], [1, 0, [:accept, "c"], 1], :ok]
[
  protected_body.sub("items[0] = saved", "items[1] = saved"),
  protected_body.sub("items[0] = saved", "items[0] = value"),
  protected_body.sub("items[0] = saved", "items[0] = saved; items.clear"),
  protected_body.sub("items[1] = value", "saved = value; items[1] = value"),
  protected_body.sub("items[1] = value", "items = value; items[1] = value"),
  protected_body.sub("    ensure", "    rescue ArgumentError\n      nil\n    ensure"),
  protected_body.gsub("saved", "value"),
  protected_body.sub("saved = items[0]", "saved = items[2]").sub("items[0] = saved", "items[2] = saved")
].each do |bad_cleanup|
  unwind.call(protected_body, bad_cleanup)
  abort "unexpected cleanup: #{bad_cleanup}"
rescue ArgumentError
  next
end
puts "Matched restored slots, pending exceptions and delivered arguments. Rejected eight unsupported cleanups."

# The consumer already holds a reference to the array. It changes both
# slots before returning or throwing, and records an external effect.
def observe_callback(code, value, raises)
  scope = Module.new
  scope.module_eval(code)
  items = ["a", "b"]
  events = []
  sink = Object.new
  failure = RuntimeError.new("consumer")
  sink.define_singleton_method(:accept) do |argument|
    events << [items.dup, argument]
    items[0] = "temporary"
    items[1] = "persistent"
    raise failure if raises
    :returned
  end
  outcome = begin
    scope::Basket.new.publish(sink, items, value)
  rescue RuntimeError => e
    raise unless e.equal?(failure)
    :consumer_error
  rescue ArgumentError
    :guard_error
  end
  [items, events, outcome]
end
[protected_body, renamed, delayed].product([false, true]).each do |body, raises|
  nil_case = observe_callback(body, nil, raises)
  abort nil_case.inspect unless nil_case == [["a", nil], [], :guard_error]
  actual = observe_callback(body, "c", raises)
  expected = [["a", "persistent"], [[["c", "c"], "c"]], raises ? :consumer_error : :returned]
  abort actual.inspect unless actual == expected
end
puts "Checked twelve callback executions with mutation, successful return, guard bypass and exception identity."

# A frozen array cannot be restored. The cleanup error is primary and
# a pending error from the callback survives as the cause.
def freeze_during_callback(body, raises)
  scope = Module.new
  scope.module_eval(body)
  items = ["a", "b"]
  sink = Object.new
  failure = RuntimeError.new("pending")
  sink.define_singleton_method(:accept) do |_|
    items.freeze
    raise failure if raises
    :returned
  end
  scope::Basket.new.publish(sink, items, "c")
  abort "expected restoration to fail"
rescue FrozenError => error
  raise unless error.receiver.equal?(items) && items == ["c", "c"]
  raise unless error.cause.equal?(raises ? failure : nil)
end
[protected_body, renamed, delayed].product([false, true]).each do |body, raises|
  freeze_during_callback(body, raises)
end
puts "Checked six FrozenError outcomes including the pending callback exception as cause."
