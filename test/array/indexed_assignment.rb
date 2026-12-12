# frozen_string_literal: true

require_relative "../../script/indexed_assignment"

before = <<~RUBY
  class Slot
    def update(make_receiver, make_index, make_value)
      make_receiver.call[make_index.call] ||= make_value.call
    end
  end
RUBY
after = before.sub("make_receiver.call[make_index.call] ||= make_value.call", <<~'RUBY'.strip)
  target = make_receiver.call
    slot = make_index.call
    target[slot] || (target[slot] = make_value.call)
RUBY

selector = "Slot#update"
mutants = [
  after.sub("slot = make_index.call", "target = make_index.call"),
  after.gsub(/\btarget\b/, "make_receiver"),
  after.sub("target = make_receiver.call\n  slot = make_index.call",
            "slot = make_index.call\n  target = make_receiver.call"),
  after.sub("target[slot] =", "target[make_index.call] ="),
  after.sub("target[slot] ||", "target[slot] &&"),
  after.sub(" = make_value.call", " = make_index.call"),
  after.sub("class Slot", "class Slot\n  def extra; end")
]
mutants.each do |code|
  abort "mutation did not change input" if code == after
  IndexedAssignment.render(before, code, selector)
  abort "unexpected recognition of #{code}"
rescue ArgumentError
  next
end

Dir.mktmpdir("indexed-proof") do |dir|
  paths = %w[before.rb after.rb proof.lean].map { File.join(dir, _1) }
  left, right, evidence = paths
  File.write(left, before)
  File.write(right, after)
  cli = [Gem.ruby, File.expand_path("../../script/indexed_assignment.rb", __dir__)]
  issued, status = Open3.capture2e(*cli, "issue", selector, left, right)
  abort issued unless status.success?
  File.binwrite(evidence, issued)
  verified, status = Open3.capture2e(*cli, "verify", selector, *paths)
  report = JSON.parse(verified)
  abort verified unless status.success? && report.fetch("scope") == "indexed_assignment" &&
                        report.fetch("checks").include?("fresh_locals") &&
                        !report.fetch("checks").include?("pinned_original_source") &&
                        report.fetch("assumptions").size == 3

  File.write(right, after.sub("target[slot] ||", "target[slot]  ||"))
  rejected, status = Open3.capture2e(*cli, "verify", selector, *paths)
  abort rejected unless status.exitstatus == 1 && JSON.parse(rejected).fetch("status") == "mismatch"

  File.write(right, after)
  File.binwrite(evidence, issued + "\n")
  rejected, status = Open3.capture2e(*cli, "verify", selector, *paths)
  abort rejected unless status.exitstatus == 1 && JSON.parse(rejected).fetch("status") == "mismatch"
end

classes = [before, after].map do |ruby|
  Module.new.module_eval(ruby + "\nSlot", __FILE__)
end
observed = classes.map do |klass|
  log = []
  array = [nil]
  operand = ->(event, value) { -> { log << event; value } }
  arguments = [operand.call(:receiver, array), operand.call(:index, 0), operand.call(:rhs, 7)]
  [klass.new.update(*arguments), array, log]
end
abort observed.inspect unless observed == [[7, [7], %i[receiver index rhs]]] * 2
call_lines = classes.map do |klass|
  observer = -> { caller_locations(1, 1).first.lineno }
  klass.new.update(-> { [nil] }, -> { 0 }, observer)
end
abort call_lines.inspect unless call_lines == [3, 5]
puts "Rechecked the two Ruby snapshots with Lean and rejected seven edits, stale input and altered proof bytes."

graph = RBS::AncestorGraph
graph_source = File.read(graph.instance_method(:register).source_location.first)
site = "parents[child] ||= Set[]"
updated = graph_source.sub(site, "begin; table = parents; key = child; table[key] || (table[key] = Set[]); end")
graph_selector = IndexedAssignment::ANCESTOR_SITE
proof = IndexedAssignment.render(graph_source, updated, graph_selector)
ArithmeticCertificate.replay(proof)
[
  graph_source.sub(site, "parents[child] || (parents[child] = Set[])"),
  updated.sub("<< parent", "<< child"),
  updated.sub("table[key] =", "table[child] ="),
  updated.sub("key = child", "key = parent")
].each do |mutant|
  abort "mutation did not change inputs" if mutant == updated
  IndexedAssignment.render(graph_source, mutant, graph_selector)
  abort "accepted a changed ancestor graph"
rescue ArgumentError
  next
end

traced_graph = Class.new(graph) do
  attr_reader :lookups

  def initialize
    @parents = {}
    @children = {}
    @lookups = []
  end

  def parents
    @lookups << :parents
    super
  end

  def children
    @lookups << :children
    super
  end
end
repeated = graph_source.sub(site, "parents[child] || (parents[child] = Set[])")
edited_graphs = [updated, repeated].map do |ruby|
  tree = Prism.parse(ruby)
  method = tree.value.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :register }
  Class.new(traced_graph) { class_eval(method.slice, __FILE__) }
end
observed_graphs = [traced_graph, *edited_graphs].map do |klass|
  instance = klass.new
  instance.register(parent: :P, child: :C)
  result = instance.register(parent: :Q, child: :C)
  [result.to_a, instance.lookups.dup, instance.parents.transform_values(&:to_a), instance.children.transform_values(&:to_a)]
end
actual, cached, duplicated = observed_graphs
expected = [%i[C], %i[parents children parents children], { C: %i[P Q] }, { P: [:C], Q: [:C] }]
repeated_lookup = [actual[0], %i[parents parents children parents children], *actual.drop(2)]
abort observed_graphs.inspect unless actual == expected && actual == cached && duplicated == repeated_lookup
puts "Verified the RBS graph append, rejected four edits and replayed the repeated lookup in CRuby."

class ReboundCache
  def probe
    @cache = {}
    initial = @cache
    compute = lambda do
      @cache = {}
      :computed
    end
    yield compute
    [initial, @cache]
  end

  def original
    probe { |compute| @cache[:name] ||= compute.call }
  end

  def saved
    probe do |compute|
      target = @cache
      target[:name] || (target[:name] = compute.call)
    end
  end

  def reread
    probe do |compute|
      unless @cache[:name]
        result = compute.call
        @cache[:name] = result
      end
    end
  end
end

cache = ReboundCache.new
abort unless cache.original == [{ name: :computed }, {}] && cache.saved == cache.original &&
             cache.reread == [{}, { name: :computed }]
puts "A right-hand side that rebinds its cache distinguishes a saved receiver from a delayed read."

require "steep"

factory = Steep::AST::Types::Factory
factory_source = File.read(factory.instance_method(:method_type).source_location.first)
factory_body = IndexedAssignment.pinned_body(factory_source, :method_type)
factory_assignment = Reader.only(factory_body.body, "factory assignment")
factory_edit = <<~RUBY.chomp
  cache_table = @method_type_cache
          cache_key = method_type
          cache_table[cache_key] || (cache_table[cache_key] = #{factory_assignment.value.slice})
RUBY
factory_updated = factory_source.sub(factory_assignment.slice, factory_edit)
factory_selector = IndexedAssignment::FACTORY_SITE
factory_proof = IndexedAssignment.render(factory_source, factory_updated, factory_selector)
ArithmeticCertificate.replay(factory_proof)
abort unless IndexedAssignment.report(factory_selector, factory_proof).fetch(:checks).include?("pinned_original_source")
delayed_factory_source = factory_source.sub(factory_assignment.slice, <<~RUBY.chomp)
  if result = @method_type_cache[method_type]
            result
          else
            converted = #{factory_assignment.value.slice}
            @method_type_cache[method_type] = converted
          end
RUBY

[
  delayed_factory_source,
  factory_updated.sub("cache_table[cache_key] =", "@method_type_cache[cache_key] ="),
  factory_updated.sub("type_params: method_type.type_params.map", "type_params: [].map"),
  factory_updated.sub("return_type: type(method_type.type.return_type)", "return_type: type(method_type.type)")
].each do |mutant|
  abort "mutation did not change factory input" if mutant == factory_updated
  IndexedAssignment.render(factory_source, mutant, factory_selector)
  abort "accepted a changed factory"
rescue ArgumentError
  next
end

def factory_subclass(source)
  definition = Prism.parse(source).value.breadth_first_search do |node|
    node.is_a?(Prism::DefNode) && node.name == :method_type
  end
  eval(<<~RUBY, TOPLEVEL_BINDING, __FILE__, __LINE__)
    module Steep
      module AST
        module Types
          ::Class.new(Factory) do
            #{definition.slice}
          end
        end
      end
    end
  RUBY
end
factory_variant = factory_subclass(factory_updated)
factory_delayed = factory_subclass(delayed_factory_source)
environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
builder = RBS::DefinitionBuilder.new(env: environment)
method_type = RBS::Parser.parse_method_type("(Integer) { (String) -> Symbol } -> String")
factory_results = [factory, factory_variant].map do |klass|
  instance = klass.new(builder:)
  result = instance.method_type(method_type)
  [result.to_s, result.equal?(instance.method_type(method_type))]
end
abort factory_results.inspect unless factory_results == [["(Integer) { (String) -> Symbol } -> String", true]] * 2

rebound_results = [factory, factory_variant, factory_delayed].map do |klass|
  subtype = Class.new(klass) do
    def params(type)
      @method_type_cache = {}
      super
    end
  end
  instance = subtype.new(builder:)
  previous = instance.instance_variable_get(:@method_type_cache)
  result = instance.method_type(method_type)
  current = instance.instance_variable_get(:@method_type_cache)
  [result.to_s, previous[method_type].equal?(result), current.empty?]
end
converted = "(Integer) { (String) -> Symbol } -> String"
expected_rebinding = [[converted, true, true], [converted, true, true], [converted, false, false]]
abort rebound_results.inspect unless rebound_results == expected_rebinding
puts "Verified Steep's method type cache with its block, warm hits, and an injected cache rebinding."

resolver = RBS::Resolver::TypeNameResolver
resolver_source = File.read(resolver.instance_method(:try_cache).source_location.first)
resolver_updated = resolver_source.sub("cache[context] ||= {}", <<~RUBY.chomp)
  begin
          context_table = cache
          context_key = context
          context_table[context_key] || (context_table[context_key] = {})
        end
RUBY
resolver_selector = IndexedAssignment::RESOLVER_SITE
resolver_proof = IndexedAssignment.render(resolver_source, resolver_updated, resolver_selector)
ArithmeticCertificate.replay(resolver_proof)

[
  resolver_updated.sub("inner = begin", "inner = (begin").sub("    inner.fetch", ").dup\n    inner.fetch"),
  resolver_updated.sub("inner.fetch(type_name)", "inner.fetch(context)"),
  resolver_updated.sub("context_key = context", "context_key = type_name")
].each do |mutant|
  abort "mutation did not change resolver input" if mutant == resolver_updated
  IndexedAssignment.render(resolver_source, mutant, resolver_selector)
  abort "accepted a changed resolver"
rescue ArgumentError
  next
end

traced_resolver = Class.new(resolver) do
  attr_reader :cache_calls

  def initialize
    super(Set.new, {})
    @cache_calls = 0
  end

  def cache
    @cache_calls += 1
    super
  end
end
resolver_method = Prism.parse(resolver_updated).value.breadth_first_search do |node|
  node.is_a?(Prism::DefNode) && node.name == :try_cache
end
resolver_variant = Class.new(traced_resolver) { class_eval(resolver_method.slice, __FILE__) }
resolver_results = [traced_resolver, resolver_variant].map do |klass|
  instance = klass.new
  missed = []
  values = [[:missing, :ctx], [:missing, :ctx], [:found, :ctx], [:found, :other]].map do |name, context|
    instance.try_cache(name, context) do
      missed << [name, context]
      name == :missing ? nil : :resolved
    end
  end
  [values, missed, instance.cache_calls, instance.cache]
end
expected_cache = { ctx: { missing: nil, found: :resolved }, other: { found: :resolved } }
expected = [[nil, nil, :resolved, :resolved], [[:missing, :ctx], [:found, :ctx], [:found, :other]], 4, expected_cache]
abort resolver_results.inspect unless resolver_results == [expected, expected]
puts "Verified that RBS resolves through the same inner Hash, including a cached nil."
