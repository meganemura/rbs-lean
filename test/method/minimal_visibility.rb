# frozen_string_literal: true

require_relative "../../script/minimal_visibility"

rows = MinimalVisibility.samples
abort "stale replay" unless File.read(File.expand_path("../MinimalVisibility.lean", __dir__)) ==
                            MinimalVisibility.proof(rows)
abort "visibility regression" unless rows.size == 34 && rows.sum { _1[:signatures].size } == 80 &&
                                    rows.all? { _1[:original] == _1[:final] }
modifiers = rows.reject { _1[:kind] == :method }.map { _1[:written] }.tally
abort modifiers.inspect unless modifiers == { nil => 18, private: 9, public: 3 }
begin
  MinimalVisibility.alternate(MinimalVisibility.source.sub("== current_visibility", "== :public"))
  abort "unrelated source admitted"
rescue ArgumentError
  nil
end

report = MinimalVisibility.corpus
abort report.inspect unless report[:files] == 92 && report[:failed] == %w[ast/ruby/annotations.rbs ast/ruby/members.rbs] &&
  report[:directives].sort == %w[ast/ruby/comment_block.rbs inline_parser.rbs inline_parser/comment_association.rbs].sort &&
  report[:byte_changes][:explicit].size == 67 && report[:byte_changes][:minimal] == ["resolver/type_name_resolver.rbs"] &&
  report[:methods] == 625 && report[:untouched_methods] == 83
changes = report.fetch(:visibility_changes)
abort changes.inspect unless changes[:minimal].empty? && changes[:explicit].empty?
klass = RBS::Resolver::TypeNameResolver
resolver = klass.build(SingleEntry.environment)
ids = changes[:original].map do |entry|
  abort "unexpected access change" unless entry.values_at(:before, :after) == %i[private public]
  name, kind, key = entry[:id]
  abort "unexpected method" unless name == "::#{klass.name}" && kind == :instance
  actual = resolver.public_send(key)
  abort "unexpected runtime owner or value" unless resolver.method(key).owner == klass &&
    actual.equal?(resolver.instance_variable_get(:"@#{key}"))
  key
end
abort ids.inspect unless ids.sort == %i[aliases all_names cache]
puts "Omitted 18 redundant modifiers across 30 attributes. All 80 access decisions matched."
puts "Changed 1 of 90 successful files versus 67 with explicit visibility. Two known alias failures remained."
puts "Checked 542 sorted and 83 untouched methods with imports retained. Three private RBS readers are public in Ruby."
