# frozen_string_literal: true

require "json"
ENV["RBS_TEST_TARGET"] = "Choice"
ENV["RBS_TEST_OPT"] = "-I #{File.expand_path("sig").dump}"
ENV["RBS_TEST_LOGLEVEL"] = "error"
require "rbs/test/setup"
require_relative "choice"
require File.expand_path("client.rb")

rows = [1, 2].product(["example", 7]).map do |arg, answer|
  begin
    actual = Choice.new(answer).pick(arg)
    abort "stub returned the wrong value" unless actual == answer
    true
  rescue RBS::Test::Tester::TypeError => e
    raise unless e.message.include?("Choice#pick") && e.message.include?("UnresolvedOverloadingError")
    false
  end
end
def consume(answer)
  begin
    Client.new.consume(Choice.new(answer))
  rescue RBS::Test::Tester::TypeError => e
    raise unless e.message.include?("Choice#pick") && e.message.include?("UnresolvedOverloadingError")
    "rejected"
  rescue NoMethodError => e
    raise unless e.receiver == answer && %i[upcase bit_length].include?(e.name)
    "missing #{e.name}"
  end
end
witness = JSON.parse(ARGV.fetch(0))
if witness
  abort "the client always passes 1" unless witness.fetch("argument") == 1
  replay = consume(witness.fetch("result"))
end
puts JSON.generate(accepted: rows, client: ["example", 7].map { consume(_1) }, replay:)
