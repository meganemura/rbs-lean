# frozen_string_literal: true

# Optional measurement on a complete shop snapshot.
# Restrict filenames to the simple model names used by this fixture.
require_relative "../../script/reader"

check = ARGV.shift if ARGV.first == "--check"
abort "Usage: ruby test/reader/coverage.rb [--check] SHOP_ROOT" unless ARGV.size == 1
root = ARGV.first
facts = File.read(File.join(root, ".railscan/facts.json"), encoding: "UTF-8")
consumer = File.read(File.join(__dir__, "consumer.rbs"), encoding: "UTF-8")
models = JSON.parse(facts, object_class: Reader::UniqueKeys).fetch("models")
results = models.flat_map do |model|
  owner = model.fetch("name")
  abort "Unsupported shop model name" unless /\A[A-Z][A-Za-z0-9]*\z/.match?(owner)
  file = owner.gsub(/([a-z])([A-Z])/, '\1_\2').downcase
  generated = File.read(File.join(root, "sig/railscan/#{file}.rbs"), encoding: "UTF-8")
  model.fetch("attributes").map do |attr|
    reader = "#{owner}##{attr.fetch("name")}"
    Reader.check(reader, "ProductCode#describe", { facts:, generated:, consumer: })
  rescue ArgumentError => e
    { reader:, status: "unsupported", reason: e.message }
  end
end
counts = results.map { _1.fetch(:status) }.tally
unless check
  puts JSON.pretty_generate(counts:, results:)
  exit
end

# Compare each named reader. A loss of coverage on one model must not
# be hidden by a gain on a different one, even when the totals agree.
actual = results.to_h do |row|
  outcome = case row.fetch(:status)
            when "compatible" then "compatible"
            when "incompatible"
              { "counterexample" => row.fetch(:checks).fetch(:reader_to_parameter).fetch(:counterexample) }
            when "unsupported" then { "unsupported" => row.fetch(:reason) }
            else abort "unexpected reader contract: #{row.inspect}"
            end
  [row.fetch(:reader), outcome]
end
abort "duplicate reader" unless actual.size == results.size
expected = JSON.parse(File.read(File.join(__dir__, "shop.json")), object_class: Reader::UniqueKeys)
changes = (expected.keys | actual.keys).reject { |name| expected[name] == actual[name] }
changes.each do |name|
  warn "#{name}: expected #{expected[name].inspect}, got #{actual[name].inspect}"
end
abort "shop reader outcomes changed" unless changes.empty?
puts JSON.generate(readers: actual.size, counts:)
