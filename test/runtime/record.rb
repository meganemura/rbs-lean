# frozen_string_literal: true

# Exercise real argument hooks, including a negative control for installation.
gem "prism", "2.1.0"
gem "rbs", "4.2.0"
ENV["RBS_TEST_TARGET"] = "RecordProbe"
ENV["RBS_TEST_OPT"] = "-I #{File.join(__dir__, 'sig').dump}"
ENV["RBS_TEST_LOGLEVEL"] = "warn"
require "rbs/test/setup"

class RecordProbe
  def required(row); end
  def optional(row); end
  def nullable(row); end
end

def outcome(method, row)
  RecordProbe.new.public_send(method, row)
  :accepted
rescue RBS::Test::Tester::TypeError => e
  raise unless e.message.include?("ArgumentTypeError")
  :rejected
end

raise "argument hook missing" unless outcome(:required, { id: "s" }) == :rejected
raise "valid control failed" unless outcome(:required, { id: 0 }) == :accepted
[[:optional, { id: nil }], [:optional, { id: "s" }], [:nullable, {}]].each do |method, row|
  result = outcome(method, row)
  puts "#{method}(#{row.inspect}) #{result}"
  abort "RBS::Test hook changed for #{method} with #{row.inspect}" if ARGV == ["--check"] && result != :accepted
end
