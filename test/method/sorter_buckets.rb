# frozen_string_literal: true

require_relative "../../script/sorter_buckets"
require "stringio"

abort "stale bucket proof" unless File.read(File.expand_path("../SorterLayout.lean", __dir__)) == SorterBuckets.proof
before = SorterBuckets.layout(SorterBuckets::SOURCE)
after = SorterBuckets.layout(SorterBuckets.fixed)
abort before.inspect unless before[:targets].size == 21 && before[:targets].uniq.size == 19 &&
  before[:initial].size == 18 && SorterBuckets.contract - before[:initial] == [:other_decls]
abort after.inspect unless after[:initial].sort == SorterBuckets.contract.sort
begin
  SorterBuckets.layout(SorterBuckets.fixed.sub("other_decls: []", "other_decls: nil"))
  abort "accepted nil initializer"
rescue ArgumentError
  nil
end

# Only run the gem's method and a fixed one-line addition. No direct
# sender edit is present on either side.
original = RBS::Sorter.new(Pathname("."))
isolated = Class.new(RBS::Sorter)
method = after.fetch(:method)
isolated.class_eval(method.slice, "one_empty_array", method.location.start_line)
fixed = isolated.new(Pathname("."))

def aliases(decls, scope = [])
  decls.flat_map do |decl|
    case decl
    when RBS::AST::Declarations::ClassAlias, RBS::AST::Declarations::ModuleAlias
      [[scope, decl.class.name, decl.new_name.to_s, decl.old_name.to_s]]
    when RBS::AST::Declarations::Class, RBS::AST::Declarations::Module, RBS::AST::Declarations::Interface
      aliases(decl.members, scope + [decl.name.to_s])
    else
      []
    end
  end
end

def observe(sorter, layout, text, checker: nil, record: nil)
  input = RBS::Parser.parse_signature(text).last
  initialized = []
  checked = {}.compare_by_identity
  visits = []
  failure = nil
  trace = TracePoint.new(:line, :raise, :return) do |ev|
    next unless ev.self.equal?(sorter) && ev.method_id == :sort_decl
    if ev.event == :line && ev.lineno == layout[:ready]
      bag = ev.binding.local_variable_get(:partitioned)
      next if checked[bag]
      checked[bag] = true
      abort "wrong initial keys" unless bag.keys == layout[:initial] && bag.values.all? { _1 == [] } &&
                                        bag.values.map(&:object_id).uniq.size == bag.size
      initialized << checker.value(bag, record) if checker
    elsif ev.event == :line && ev.lineno == layout[:line]
      item = ev.binding.local_variable_get(:member)
      bag = ev.binding.local_variable_get(:partitioned)
      abort "unexpected fallback" unless item.is_a?(RBS::AST::Declarations::ClassAlias)
      if checker && !checker.value([item], record.fields.fetch(:other_decls))
        abort "fallback item violates its RBS contract"
      end
      visits << [item, bag]
    elsif ev.event == :raise && ev.lineno == layout[:line]
      ex = ev.raised_exception
      if ex.is_a?(NoMethodError) && ex.receiver.nil? && ex.name == :<< &&
         !ev.binding.local_variable_get(:partitioned).key?(:other_decls)
        failure = ex
      end
    elsif ev.event == :return
      bag = ev.binding.local_variable_get(:partitioned)
      next unless bag && bag.key?(:other_decls)
      abort "completed record violates its RBS contract" if checker && !checker.value(bag, record)
      items = visits.filter_map { |item, source| item if source.equal?(bag) }
      [bag[:other_decls], ev.return_value.members.last(items.size)].each do |actual|
        abort "lost or reordered alias" unless actual.size == items.size &&
          items.zip(actual).all? { |a, b| a.equal?(b) }
      end
    end
  end
  sorted = trace.enable { input.map { sorter.sort_decl(_1) } }
  out = StringIO.new
  RBS::Writer.new(out: out).write(sorted)
  reparsed = RBS::Parser.parse_signature(out.string).last
  abort "changed alias scope, order or name" unless aliases(reparsed) == aliases(input)
  { bytes: out.string, json: sorted.to_json, visits: visits.size, initialized: }
rescue NoMethodError => e
  raise unless failure.equal?(e) && visits.size == 1
  { failed: true, initialized:, visits: visits.size }
end

env = SingleEntry.environment
record = env.type_alias_decls.fetch(RBS::TypeName.parse("::RBS::Sorter::partitioned")).decl.type
abort "different signature" unless record.fields.keys == SorterBuckets.contract
checker = RBS::Test::TypeCheck.new(self_class: RBS::Sorter, builder: RBS::DefinitionBuilder.new(env:),
                                   sample_size: nil, unchecked_classes: [])
minimal = File.read(File.expand_path("sorter_alias.rbs", __dir__))
bad = observe(original, before, minimal, checker:, record:)
good = observe(fixed, after, minimal, checker:, record:)
abort bad.inspect unless bad == { failed: true, initialized: [false], visits: 1 }
abort good.inspect unless good[:initialized] == [true] && good[:bytes] == minimal && good[:visits] == 1
mixed = "module M\n  class C = Object\n  def z: () -> void\n  class D = String\nend\n"
abort "two aliases expected" unless observe(fixed, after, mixed)[:visits] == 2

root = SingleEntry::ROOT + "sig"
recovered = []
files = root.glob("**/*.rbs").sort
files.each do |file|
  text = file.read
  old = observe(original, before, text)
  new = observe(fixed, after, text)
  abort "repair failed" if new[:failed]
  if old[:failed]
    abort "missing fallback" unless new[:visits].positive?
    recovered << file.relative_path_from(root).to_s
  else
    abort "changed output in #{file}" unless old == new
  end
end
abort recovered.inspect unless files.size == 92 && recovered == %w[ast/ruby/annotations.rbs ast/ruby/members.rbs]
puts "Sorter buckets: 21 append sites, 19 targets, 18 original arrays. The one-array edit satisfied the declared record."
puts "Reparsed 92 files, preserving 90 RBS and JSON outputs and recovering two class alias cases."
