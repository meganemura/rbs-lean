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
  abort verified unless status.success? && JSON.parse(verified).fetch("scope") == "indexed_assignment"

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
