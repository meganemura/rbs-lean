# frozen_string_literal: true

require_relative "../../script/keyword_update"

report = KeywordUpdate.compare
abort report.inspect unless report.values_at(:calls, :reads, :failures) == [128, 896, []]

# Execute only this fixed mutation of the installed gem's update method.
# The isolated subclass inherits the same readers and constructor.
original = KeywordUpdate::SOURCE
method = KeywordUpdate.declarations(original).first.slice
target = "location: location"
abort "ambiguous edit" unless method.scan(target).size == 1 && original.scan(method).size == 1
changed = method.sub(target, "location: self.location")
program = KeywordUpdate.project(original.sub(method, changed))
klass = Class.new(KeywordUpdate::DECL)
klass.class_eval(changed)
keys = program[:constructor][:readers]
source, replacement = KeywordUpdate.fixture
args = keys.to_h { [_1, source.public_send(_1)] }
incoming = keys.to_h { [_1, replacement.public_send(_1)] }.merge(location: nil)
old = klass.new(**args)
abort "wrong fixture" unless old.location && old.location.equal?(old.update.location)
contracts = KeywordUpdate.contracts(keys)
stale = KeywordUpdate.observe(old, incoming, program, contracts) do |kwargs, actual|
  expected = source.update(**kwargs)
  abort "declaration equality changed" unless actual == expected && expected == actual
  before = JSON.parse(expected.to_json)
  after = JSON.parse(actual.to_json)
  if kwargs.key?(:location)
    abort "stale location not exposed" unless expected.location.nil? && actual.location.equal?(source.location) &&
                                              before.fetch("location").nil? && after.fetch("location")
    after["location"] = nil
  end
  abort "unrelated serialization change" unless before == after
end
abort stale.inspect unless stale[:calls] == 128 && stale[:reads] == 896 &&
                           stale[:failures].size == 64 && stale[:failures].all? { _1.include?(:location) }

bad = [
  ["location: self.location", "location: nil"],
  ["location: self.location", "location: self.unknown"],
  ["location: self.location", "location: self.location()"],
  ["location: self.location", "**rest"],
  ["self.class.new", "self.class.build"],
  ["self.class.new", "self.new"],
  ["self.class.new", "name = self.name; self.class.new"],
  [target, "location: read(location)"],
  [target, "location: location || self.location"],
  [target, "typo: location"],
  [target, "**other"],
  [target, "location: location, location: location"]
].map { |from, to| original.sub(method, method.sub(from, to)) }
bad << original.sub("@location = location", "@location = nil")
bad.each do |text|
  abort "empty mutation" if text == original
  begin
    KeywordUpdate.project(text)
    abort "unsupported update admitted"
  rescue ArgumentError
    next
  end
end
puts "Class#update: 128 subsets and 896 reader identities matched. Rejected #{bad.size} unsupported edits."
puts "Stale forwarding failed on all 64 explicit nil calls despite RBS conformance and ==. JSON exposed the stale locations."
