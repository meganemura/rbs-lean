# frozen_string_literal: true

require_relative "../../script/single_entry"

report = SingleEntry.compare
abort "expected RBS 4.2.0" unless report[:version] == "4.2.0"
names = %w[ModuleAliasEntry ClassAliasEntry InterfaceEntry TypeAliasEntry ConstantEntry GlobalEntry]
ids = names.product(%w[name decl]).map { |klass, reader| "#{SingleEntry::PREFIX}#{klass}##{reader}" }
rows = report.fetch(:readers)
abort report.inspect unless ids.sort == rows.map { _1.fetch("id") }.sort
rows.each do |row|
  receiver, name = row.fetch("id").split("#")
  abort row.inspect unless row.fetch("owner") == SingleEntry::OWNER && row.fetch("observations").positive?
  if name == "name"
    expected = receiver.end_with?("::GlobalEntry") ? "::Symbol" : "::RBS::TypeName"
    abort row.inspect unless row.fetch("index").zero? && row.fetch("type") == expected
  else
    abort row.inspect unless row.fetch("index") == 1 && row.fetch("type").include?("::RBS::AST::")
  end
end
env = SingleEntry.environment
reqs = SingleEntry.requests(env)
query = reqs.find { _1[:id] == "::RBS::Environment::GlobalEntry#name" }
abort query.inspect unless query[:parameters] == %w[N D] && query[:result] == "N"
# Simulate a mistaken reader projection. The inherited owner stays the
# same. Its second parameter is the declaration and cannot type the name.
wrong = oracle([query.merge(result: "D")], "--generic-reader").first
global = env.global_decls.values.first
builder = RBS::DefinitionBuilder.new(env:)
runtime = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
wrong_type = RBS::Parser.parse_type(wrong.fetch("type"))
abort wrong.inspect unless wrong["ok"] && wrong["owner"] == "::#{global.method(:name).owner.name}" &&
  wrong["index"] == 1 && runtime.value(global.decl, wrong_type) && !runtime.value(global.name, wrong_type)
# CRuby itself does not enforce initialize's parameter contract.
invalid = global.class.new(name: "wrong", decl: global.decl, context: global.context)
abort "wrong control" unless invalid.name == "wrong" && !runtime.value(invalid.name, RBS::Parser.parse_type("::Symbol"))
source = SingleEntry::SOURCE.read
changes = [
  source.sub("attr_reader :name", "attr_reader :other"),
  source.sub("class GlobalEntry < SingleEntry", "class GlobalEntry < Other"),
  source.sub("class GlobalEntry < SingleEntry", "class GlobalEntry < SingleEntry\n      def name = nil"),
  source.sub("class GlobalEntry < SingleEntry", "class UnknownEntry < SingleEntry"),
  source.sub("class GlobalEntry < SingleEntry", "class ClassAliasEntry < SingleEntry")
]
changes.each do |ruby|
  abort "unchanged mutation" if ruby == source
  begin
    SingleEntry.requests(env, ruby:)
    abort "accepted an altered Ruby inventory"
  rescue ArgumentError
    next
  end
end
puts "SingleEntry: 12 reader substitutions across six subclasses, #{rows.sum { _1['observations'] }} CRuby reads including a module alias control."
puts "Caught a wrong slot with the same owner, an invalid constructor value and #{changes.size} unsupported Ruby changes."
