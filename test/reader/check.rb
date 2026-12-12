# frozen_string_literal: true

# Exercise the actual CLI, RBS parser and Lean binary on the saved projection.
require "json"
require "digest"
require "open3"
require "tmpdir"

ROOT = File.expand_path("../..", __dir__)
FILES = { facts: "facts.json", generated: "order.rbs", consumer: "consumer.rbs" }.transform_values do |path|
  File.read(File.join(__dir__, path))
end.freeze
FACTS, GENERATED, CONSUMER = FILES.values
TARGET = "ProductCode#describe"

def run(expected, name = "status", **changes)
  files = FILES.merge(changes)
  reader = "Order##{name}"
  Dir.mktmpdir do |dir|
    paths = files.map do |key, text|
      path = File.join(dir, key.to_s)
      File.binwrite(path, text)
      path
    end
    out, err, code = Open3.capture3(Gem.ruby, File.join(ROOT, "script/reader.rb"), reader, TARGET, *paths)
    expected_code = { "compatible" => 0, "reader_mismatch" => 1, "incompatible" => 1, "unsupported" => 2 }.fetch(expected)
    abort "#{reader}: #{out} #{err}" unless code.exitstatus == expected_code
    row = JSON.parse(out)
    abort out unless row.fetch("status") == expected
    if expected == "unsupported"
      abort out if row.fetch("reason").empty? || row.key?("checks")
    else
      abort out unless row.fetch("scope") == "saved_read_domains_only" &&
                       row.fetch("reader") == reader && row.fetch("target") == TARGET &&
                       row.fetch("sha256") == files.transform_keys(&:to_s).transform_values { Digest::SHA256.hexdigest(_1) }
    end
    row
  end
end

def verify(row, expected = {})
  checks = row.fetch("checks").transform_keys(&:to_sym)
  abort row.inspect unless checks.keys.sort == %i[facts_to_reader reader_to_facts reader_to_parameter]
  checks.each do |key, result|
    want = expected.key?(key) ? { "included" => false, "counterexample" => expected.fetch(key) } : { "included" => true }
    abort "#{key}: #{result} != #{want}" unless result == want
  end
end

verify(run("compatible"))
latest = FACTS.sub("10", "17")
verify(run("compatible", facts: latest))
verify(run("incompatible", "note", facts: latest), reader_to_parameter: nil)
verify(run("compatible", generated: GENERATED.sub('"pending" | "paid"', '"paid" | "pending"')))
verify(run("incompatible", "note"), reader_to_parameter: nil)
verify(run("compatible", "note", consumer: CONSUMER.sub("(String)", "(String?)")))
verify(run("compatible", "coupon_id", consumer: CONSUMER.sub("(String)", "(Integer?)")))
verify(run("incompatible", consumer: CONSUMER.sub("(String)", '("pending" | "paid")')), reader_to_parameter: "shipped")
verify(run("reader_mismatch", generated: GENERATED.sub(' | "shipped"', "")), facts_to_reader: "shipped")
verify(run("reader_mismatch", "note", facts: FACTS.sub(/("name": "note",\s*"null": )true/, '\1false')),
       reader_to_facts: nil, reader_to_parameter: nil)

# Each mutation starts from a passing status query. A failure to extract
# a unique, supported contract must never look like a failed inclusion.
bad_facts = [
  "{", "null", "[]", FACTS.sub("10", "11"), FACTS.sub("10", "17.0"), FACTS.sub("10", "18"), FACTS.sub('"models": [', '"models": [null,'),
  FACTS.sub('"attributes": [', '"attributes": [1,'),
  FACTS.sub('"null": false', '"null": 0'),
  FACTS.sub('"null": false', '"null": true, "n\u0075ll": false'),
  FACTS.sub('"name": "status"', '"name": false'), FACTS.sub('"note"', '"status"'),
  FACTS.sub('"attributes":', '"virtual_attributes": [{"name":"status"}], "attributes":'),
  FACTS.sub(/"reads": ".*pending.*"/, '"reads": null'),
  FACTS.sub(/"reads": ".*pending.*"/, '"reads": "untyped"'),
  FACTS.sub(/"reads": ".*pending.*"/, '"reads": "String String"'),
  FACTS.sub('"models": [', '"models": [{"name":"Order"},'),
  FACTS + "\xff".b
]
bad_generated = [
  GENERATED.sub("include ::Order::_Record", "include ::Order::_Other"),
  GENERATED.sub("def status:", "def other:"),
  GENERATED.sub("def status: ()", "def status: (Integer)"),
  GENERATED.sub("def status:", "alias status note\n  def status:"),
  GENERATED.sub("def status:", "def status: () -> String\n  def status:"),
  GENERATED.sub('("pending" | "paid" | "shipped")', "untyped"),
  GENERATED + "class Order\nend\n",
  GENERATED + "interface ::Order::_Record\nend\n",
  *["include ::Order::_Record", "include ::Other", "prepend ::Other", "def status: () -> Integer",
    "attr_reader status: Integer", "alias status note"].map { |line| GENERATED.sub("\nend", "\n  #{line}\nend") }
]
bad_consumer = [
  CONSUMER + "class Order\nend\n", CONSUMER + "class ProductCode::String\nend\n",
  CONSUMER.sub("def describe", "class String\n  end\n  def describe"),
  CONSUMER.sub("def describe", "private\n  def describe"),
  CONSUMER.sub("def describe", "alias describe other\n  def describe"),
  CONSUMER.sub("def describe", "def self.describe"),
  CONSUMER.sub("def describe", "prepend ::Other\n  def describe"),
  *["(String) -> String | (Integer)", "(?String)", "(String, String)", "(name: String)",
    "(String) { () -> String }", "(untyped)", "(nil)", "(*)"].map { |params| CONSUMER.sub("(String)", params) }
]
{ facts: bad_facts, generated: bad_generated, consumer: bad_consumer }.each do |key, cases|
  cases.each_with_index do |text, i|
    abort "ineffective #{key} mutation #{i}" if text == FILES.fetch(key)
    run("unsupported", key => text)
  end
end
puts "Reader CLI: 10 comparisons, #{bad_facts.size + bad_generated.size + bad_consumer.size} unsupported inputs."
