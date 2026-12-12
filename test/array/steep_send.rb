# frozen_string_literal: true

require "steep"
require "open3"
require "tmpdir"

assignments = {
  "o.attr ||= 1" => [:send, 2, :attr],
  "o.attr &&= 1" => [:send, 2, :attr],
  "o[0] ||= 1" => [:send, 3, :[]],
  "o[0, 1] &&= 1" => [:send, 4, :[]],
  "o&.attr ||= 1" => [:csend, 2, :attr]
}

requests = assignments.filter_map do |source, expected|
  buffer = Parser::Source::Buffer.new("example.rb", 1, source: source)
  lhs, = Steep::Source.new_parser.parse(buffer).children
  abort source unless [lhs.type, lhs.children.length, lhs.children.fetch(1)] == expected
  next unless lhs.type == :send

  # Steep duplicates this child array and changes the selector slot.
  children = lhs.children.dup
  children[1] = :"#{children[1]}="
  abort source unless children == lhs.children.map.with_index { |child, i| i == 1 ? :"#{child}=" : child }
  { id: source, access: "overwrite", length: lhs.children.length, index: 1 }
end

results = oracle(requests, "--array")
abort results.inspect unless results.size == 4 && results.all? { _1.fetch("ok") }

# The Parser builder only inserts :[] as a selector when emit_index
# is disabled. With the other setting op_assign instead gets :indexasgn.
abort if Steep::Source::Builder.emit_index
alternate = Class.new(Steep::Source::Builder)
alternate.emit_index = true
buffer = Parser::Source::Buffer.new("index.rb", 1, source: "o[0] ||= 1")
lhs, = Prism::Translation::Parser34.new(alternate.new).parse(buffer).children
abort lhs.inspect unless lhs.type == :indexasgn && lhs.children.fetch(1).type == :int

# Parser::AST::Node.new alone does not establish the send layout.
short = Parser::AST::Node.new(:send, [nil])
bad = oracle([{ id: "synthetic", access: "overwrite", length: short.children.length, index: 1 }], "--array").first
abort bad.inspect unless bad.fetch("failed") == ["extends"]
puts "Checked four Steep send layouts, two other AST node kinds, and one short synthetic send."

# Observe what the recursive synthesize call receives after node.updated.
Dir.mktmpdir("steep-send") do |dir|
  Dir.chdir(dir) do
    Dir.mkdir("sig")
    File.write("Steepfile", "target :app do\n  signature 'sig'\n  check 'demo.rb'\nend\n")
    File.write("demo.rb", <<~RUBY)
      class Demo
        attr_accessor :level
        def fill
          self.level ||= 7
        end
        def fill_at(values)
          values[0] ||= 7
        end
      end
    RUBY
    File.write("sig/demo.rbs", <<~RBS)
      class Demo
        attr_accessor level: Integer?
        def fill: () -> Integer
        def fill_at: (Array[Integer?]) -> Integer
      end
    RBS
    File.write("observe.rb", <<~'RUBY')
      require "json"
      require "steep"
      TracePoint.new(:call) do |event|
        next unless event.defined_class == Steep::TypeConstruction && event.method_id == :synthesize
        node = event.binding.local_variable_get(:node)
        next unless node.type == :send && %i[level= []=].include?(node.children[1])
        receiver, name, *args = node.children
        row = [receiver.type, name, args.map { _1.children.fetch(0) }]
        File.open("observed.jsonl", "a") { _1.puts(JSON.generate(row)) }
      end.enable
    RUBY
    preload = [ENV["RUBYOPT"], "-rbundler/setup", "-r./observe.rb"].compact.join(" ")
    output, status = Open3.capture2e({ "RUBYOPT" => preload },
                                    Gem.ruby, Gem.bin_path("steep", "steep"), "check", "-j1")
    abort output unless status.success?
    observed = File.readlines("observed.jsonl").map { JSON.parse(_1) }
    expected = [["self", "level=", [7]], ["lvar", "[]=", [0, 7]]]
    abort observed.inspect unless observed.uniq.sort == expected.sort
  end
end
puts "Steep synthesized the expected setter calls with the original receiver and arguments."

def observe_index_assignment
  events = []
  values = [nil]
  receiver = -> { events << :receiver; values }
  index = -> { events << :index; 0 }
  rhs = -> { events << :rhs; 7 }
  result = yield receiver, index, rhs
  [result, values, events]
end

original = observe_index_assignment { |receiver, index, rhs| receiver.call[index.call] ||= rhs.call }
expanded = observe_index_assignment do |receiver, index, rhs|
  receiver.call[index.call] || (receiver.call[index.call] = rhs.call)
end
abort original.inspect unless original == [7, [7], %i[receiver index rhs]]
abort expanded.inspect unless expanded == [7, [7], %i[receiver index receiver index rhs]]
puts "CRuby distinguished the evaluation order of the original assignment and its source expansion."

def observe_cached_assignment(initial, failure)
  events = []
  values = [initial]
  observe = lambda do |stage|
    events << stage
    raise RuntimeError, stage.to_s if stage == failure
  end
  values.define_singleton_method(:[]) do |index|
    observe.call(:read)
    super(index)
  end
  values.define_singleton_method(:[]=) do |index, value|
    observe.call(:write)
    super(index, value)
  end
  receiver = -> { observe.call(:receiver); values }
  index = -> { observe.call(:index); 0 }
  rhs = -> { observe.call(:rhs); 7 }
  result = yield(receiver, index, rhs)
  [result, values, events]
rescue RuntimeError => error
  [error.class, error.message, values, events]
end

[nil, false, 0].product([nil, :receiver, :index, :read, :rhs, :write]).each do |initial, failure|
  original = observe_cached_assignment(initial, failure) do |receiver, index, rhs|
    receiver.call[index.call] ||= rhs.call
  end
  cached = observe_cached_assignment(initial, failure) do |receiver, index, rhs|
    target = receiver.call
    slot = index.call
    target[slot] || (target[slot] = rhs.call)
  end
  abort [initial, failure, original, cached].inspect unless original == cached
end
puts "Saving the receiver and index matched 18 CRuby runs, including short circuits and exceptions."
