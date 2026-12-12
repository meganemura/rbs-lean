# frozen_string_literal: true

# Only load the two controlled variants in this test. Isolate hooks
# from the adapter and from other RBS checks.
require "json"
if ARGV.include?("--hook")
  ENV["RBS_TEST_TARGET"] = "Text,Count"
  ENV["RBS_TEST_OPT"] = "-I #{File.join(__dir__, "consume.rbs").dump}"
  ENV["RBS_TEST_LOGLEVEL"] = "error"
  require "rbs/test/setup"
end

class Text
  def accept(value)
    value.bytesize
  end
end

class Count
  def accept(value)
    value.bit_length
  end
end

code = File.read(File.join(__dir__, "consume.rb"))
value = JSON.parse(STDIN.read).fetch("value")
abort unless value == ""
[false, true].each do |changed|
  scope = Module.new
  scope.module_eval(changed ? code.sub("saved.accept", "text.accept") : code)
  items = [1]
  begin
    result = scope::Basket.new.publish(Text.new, items, Count.new, value)
    abort "expected rejection by Count" if changed
    abort "wrong Text result" unless result == 0
  rescue (ARGV.include?("--hook") ? RBS::Test::Tester::TypeError : NoMethodError) => e
    raise unless changed
    if ARGV.include?("--hook")
      raise unless e.message.include?("Count#accept") && e.message.include?("ArgumentTypeError")
    else
      raise unless e.name == :bit_length && e.receiver.equal?(value)
    end
  end
  abort "expected the same write" unless items == [value]
end
