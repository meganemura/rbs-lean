# frozen_string_literal: true

# Reproduce the nonempty example from the generated intersection corpus.
gem "prism", "2.1.0"
gem "rbs", "4.2.0"
require "scarp"
require "tmpdir"
require "yaml"
Dir.chdir(__dir__) do
  Dir.mktmpdir do |dir|
    commands = {
      "Steep" => [{}, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1"],
      "Scarp" => [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]
    }
    commands.each do |name, args|
      path = File.join(dir, "observations.yml")
      abort "#{name} failed" unless system(*args, "--save-expectations=#{path}")
      abort "#{name} diagnostic changed" unless YAML.safe_load_file(path) == YAML.safe_load_file("expectations.yml")
      File.unlink(path)
    end
  end
end

ENV["RBS_TEST_TARGET"] = "IntersectionExample"
ENV["RBS_TEST_OPT"] = "-I #{File.join(__dir__, 'sig').dump}"
ENV["RBS_TEST_LOGLEVEL"] = "warn"
require "rbs/test/setup"
require_relative "lib/example"
example = IntersectionExample.new
abort "valid call failed" unless example.pass("s") == "s"
[1, "other"].each do |value|
  example.pass(value)
  abort "expected rejection of #{value.inspect}"
rescue RBS::Test::Tester::TypeError => e
  raise unless e.message.include?("ArgumentTypeError") && e.message.include?("IntersectionExample#pass")
end
puts "Replayed the inhabited intersection with RBS::Test and CRuby."
