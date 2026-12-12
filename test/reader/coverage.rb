# frozen_string_literal: true

# Optional measurement on a complete format-10 shop snapshot.
# Restrict filenames to the simple model names used by this fixture.
require_relative "../../script/reader"

abort "Usage: ruby test/reader/coverage.rb SHOP_ROOT" unless ARGV.size == 1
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
puts JSON.pretty_generate(counts: results.map { _1.fetch(:status) }.tally, results:)
