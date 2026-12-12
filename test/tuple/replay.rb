# frozen_string_literal: true

# Keep the hook confined to this process and check a bad input as a control.
require "json"
hook = ARGV == ["--hook"]
if hook
  ENV["RBS_TEST_TARGET"] = "Cart"
  ENV["RBS_TEST_OPT"] = "-I #{File.expand_path("sig").dump}"
  ENV["RBS_TEST_LOGLEVEL"] = "error"
  require "rbs/test/setup"
end
require File.expand_path("cart.rb")

report = JSON.parse(STDIN.read)
values = report.fetch("before")
text = report.fetch("value")
abort report.inspect unless values == [0] && text == "" && report.fetch("index") == 0
cart = Cart.new
if hook
  begin
    cart.change([0], 12)
    abort "hook missed a non-string update"
  rescue RBS::Test::Tester::TypeError => e
    raise unless e.message.include?("Cart#change") && e.message.include?("ArgumentTypeError")
  end
end
begin
  cart.total(values, text)
  abort "expected the caller to fail after the write"
rescue (hook ? RBS::Test::Tester::TypeError : NoMethodError) => e
  if hook
    raise unless e.is_a?(RBS::Test::Tester::TypeError) && e.message.include?("Cart#total") &&
                 e.message.include?("ArgumentTypeError") && e.message.include?(values.inspect)
    e = e.cause
  end
  raise unless e.is_a?(NoMethodError) && e.name == :bit_length && e.receiver.equal?(text) && values == [text]
end
puts hook ? "RBS::Test reported the mutated argument. Its cause was the original NoMethodError." :
            "CRuby reproduced NoMethodError on String#bit_length."
