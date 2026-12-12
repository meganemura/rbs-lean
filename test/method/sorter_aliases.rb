# frozen_string_literal: true

require_relative "../../script/sorter_aliases"
require "stringio"

abort "stale alias projection" unless File.read(File.expand_path("../SorterAliasLayout.lean", __dir__)) == SorterAliases.proof

def inventory(decl)
  decl.members.filter_map do |m|
    next unless SorterAliases::TYPES.value?(m.class)
    [decl.name.to_s, SorterAliases.alias_kind(m), m.new_name.to_s, m.old_name.to_s]
  end.sort
end

# Compare the declaration targets and method alias types in the
# resolved environment, independently of the branch trace.
def resolved(text)
  Dir.mktmpdir do |dir|
    path = Pathname(dir) + "cases.rbs"
    path.write(text)
    loader = RBS::EnvironmentLoader.new
    loader.add(path:)
    env = RBS::Environment.from_loader(loader).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env:)
    %w[ScopeA ScopeB].to_h do |scope|
      owner = RBS::TypeName.parse("::#{scope}")
      tag = RBS::TypeName.parse("::#{scope}::Tag")
      aliases = [builder.build_instance(owner), builder.build_singleton(owner)].map do |definition|
        g = definition.methods.fetch(:g)
        abort "changed method target" unless g.defined_in == owner && g.alias_of == definition.methods.fetch(:f)
        Reader.only(g.method_types, "alias signature").to_s
      end
      [scope, [env.normalize_module_name!(tag).to_s, *aliases]]
    end
  end
end

def observe(sorter, data, decl)
  trace_rows = []
  failure = nil
  trace = TracePoint.new(:line, :raise) do |event|
    next unless event.self.equal?(sorter) && event.method_id == :sort_decl
    site = data[:appends].values.find { _1.last == event.lineno }
    next unless site
    if event.event == :raise
      failure = event.raised_exception
      next
    end
    key = site.first
    member = event.binding.local_variable_get(:member)
    bag = event.binding.local_variable_get(:partitioned)
    kind = SorterAliases.alias_kind(member)
    chain = data[:chains].fetch(kind)
    predicted = data[:classes].find { chain.include?("::#{_1.name}") }
    matched = data[:classes].find { _1 === member }
    abort "case mismatch" unless predicted == matched
    dest = case matched&.name
           when nil then :other
           when "RBS::AST::Members::Alias" then member.singleton? ? :singleton : :instance
           else abort "unexpected arm"
           end
    abort "wrong target" unless data[:appends].fetch(dest).first == key
    abort "wrong initialization" unless bag.key?(key) == data[:layout][:initial].include?(key)
    trace_rows << [member, bag, key]
  end
  sorted = trace.enable { sorter.sort_decl(decl) }
  [trace_rows, sorted]
rescue NoMethodError => e
  raise unless failure.equal?(e) && e.name == :<< && e.receiver.nil?
  [trace_rows, nil]
end

source = File.read(File.expand_path("sorter_aliases.rbs", __dir__))
expected = {
  "ScopeA" => ["::Object", "() -> ::Integer", "() -> ::String"],
  "ScopeB" => ["::Enumerable", "() -> ::String", "() -> ::Integer"]
}
abort "incorrect input contract" unless resolved(source) == expected

[SorterBuckets::SOURCE, SorterBuckets.fixed].each_with_index do |code, version|
  data = SorterAliases.projection(code)
  klass = RBS::Sorter
  if version == 1
    klass = Class.new(RBS::Sorter)
    method = data[:layout][:method]
    klass.class_eval(method.slice, "one_empty_array", method.location.start_line)
  end
  sorter = klass.new(Pathname("."))
  inputs = RBS::Parser.parse_signature(source).last
  results = inputs.map do |decl|
    trace_rows, result = observe(sorter, data, decl)
    abort "lost an alias" unless trace_rows.size == 3
    abort "wrong observed keys" unless trace_rows.map(&:last) ==
      %i[public_instance_methods public_singleton_methods other_decls]
    trace_rows.each do |member, bag, key|
      abort "wrong payload" unless decl.members.any? { _1.equal?(member) }
      if version.zero? && key == :other_decls
        abort "expected missing bucket" if bag.key?(key)
      else
        abort "lost payload" unless bag.fetch(key).count { _1.equal?(member) } == 1
      end
      if member.is_a?(RBS::AST::Members::Alias)
        shadow = [RBS::AST::Members::Base, *data[:classes]].find { _1 === member }
        abort "overlap ignored" unless shadow == RBS::AST::Members::Base
      end
    end
    if version.zero?
      abort "expected declaration alias failure" if result
      # Both method aliases alone must already work on the original.
      methods = decl.update(members: decl.members.reject { _1.is_a?(RBS::AST::Declarations::AliasDecl) })
      abort "method alias changed" unless inventory(sorter.sort_decl(methods)) == inventory(methods)
    else
      abort "altered scope or method kind" unless result && inventory(result) == inventory(decl)
    end
    result
  end
  next if version.zero?
  out = StringIO.new
  RBS::Writer.new(out: out).write(results)
  reparsed = RBS::Parser.parse_signature(out.string).last
  abort "alias round trip" unless reparsed.map { inventory(_1) } == inputs.map { inventory(_1) }
  abort "resolved aliases changed" unless resolved(out.string) == expected
end
puts "Sorter aliases: checked 12 routes in two scopes, preserving two declaration targets and four method signatures."
