# frozen_string_literal: true

require_relative "sorter_trace"
require "stringio"

def version(direct)
  projection = SorterUpdates.inspect_bypass(SorterUpdates.bypass(direct:))
  abort "incorrect array source" unless projection[:direct] == direct
  klass = Class.new(RBS::Sorter)
  method = projection[:method]
  klass.class_eval(method.slice, "isolated_direct_sort", method.location.start_line)
  [klass.new(Pathname(".")), projection]
end

def execute(sorter, projection, input, contracts)
  created = []
  seen = []
  trace = TracePoint.new(:call, :line) do |event|
    if event.event == :call && event.method_id == :initialize && SorterTrace::CLASSES.include?(event.self.class)
      abort "unexpected constructor" unless event.defined_class == event.self.class
      created << event.self
    elsif event.event == :line && event.method_id == :sort_decl && event.self.equal?(sorter) &&
          event.lineno == projection[:visibility]
      seen << [event.binding.local_variable_get(:decl), event.binding.local_variable_get(:members)]
    end
  end
  frames = trace.enable { SorterTrace.observe(sorter, input, projection[:lines]) }
  abort "unexpected input" unless frames.last.input.equal?(input)
  frames.each do |frame|
    SorterTrace.check(frame, projection, *contracts.fetch(frame.input.class))
    final_receiver = frame.groups.last[1][1]
    abort "receiver identity" unless final_receiver.equal?(frame.input) == (frame.groups.size == 1)
    abort "allocation identity" unless frame.result.equal?(frame.groups.first.last.last) == (frame.groups.size == 1)
  end
  returned = frames.flat_map { _1.groups.map { |group| group.last.last } }
  abort "wrong allocation count or identity" unless created.size == returned.size &&
    created.zip(returned).all? { |a, b| a.equal?(b) }
  if projection.key?(:direct)
    abort "missing visibility pass" unless seen.size == frames.size
    seen.zip(frames).each { |(decl, _), frame| abort "unexpected receiver" unless frame.input.equal?(decl) }
  end
  if frames.size == 2
    child, parent = frames
    abort "wrong nested input" unless child.input.equal?(parent.input.members.fetch(0))
    if projection.key?(:direct)
      abort "mapped child missing" unless seen.last.last.fetch(0).equal?(child.result)
    end
    expected = projection[:direct] == false ? child.input : child.result
    abort "recursive result mismatch" unless parent.result.members.fetch(0).equal?(expected)
  end
  output = StringIO.new
  RBS::Writer.new(out: output).write([frames.last.result])
  [created.size, output.string, frames.last.result.to_json]
end

original = SorterTrace.version([true, true])
edited = version(true)
control = version(false)
contracts = SorterUpdates.programs.to_h do |name, program|
  klass = RBS::AST::Declarations.const_get(name, false)
  keys = program[:constructor][:readers]
  [klass, [keys, KeywordUpdate.contracts(keys, klass:)]]
end
counts = [0, 0, 0]
%w[class module interface].product([false, true]).each do |kind, nested|
  next if nested && kind == "interface"
  body = "def z: () -> void\ndef a: () -> void"
  body = "class Nested\n#{body}\nend" if nested
  name = kind == "interface" ? "_Sample" : "Sample"
  text = "#{kind} #{name}\n#{body}\nend\n"
  before, after, stale = [original, edited, control].map.with_index do |args, i|
    decl = RBS::Parser.parse_signature(text).last.fetch(0)
    count, *observations = execute(*args, decl, contracts)
    abort "unexpected number of declarations" unless count == (nested ? 2 : 1) * (i.zero? ? 2 : 1)
    counts[i] += count
    observations
  end
  abort "direct output changed" unless before == after
  abort "wrong control output" unless before.zip(stale).all? { |x, y| (x != y) == nested }
end

# The original update method builds self.class. An initializer can
# publish its new object or raise before the next local is calculated.
def subclass_witness(sorter, reject_unsorted:)
  source = RBS::Parser.parse_signature("class Sample\n def z: () -> void\n def a: () -> void\nend\n").last.first
  fields = SorterUpdates.programs.fetch("Class").dig(:constructor, :readers).to_h { [_1, source.public_send(_1)] }
  published = []
  error = Class.new(StandardError)
  enabled = false
  klass = Class.new(source.class) do
    define_method(:initialize) do |**kwargs|
      super(**kwargs)
      if enabled
        published << self
        raise error if reject_unsorted && members.first.name == :z
      end
    end
  end
  input = klass.new(**fields)
  enabled = true
  abort "unexpected lookup" unless klass.instance_method(:update).owner == source.class &&
                                   klass.instance_method(:initialize).owner == klass
  begin
    result = sorter.sort_decl(input)
    abort "unpublished output" unless result.equal?(published.last)
    [published.size, result.equal?(published.first), result.members.map(&:name)]
  rescue error
    [published.size, :raised]
  end
end

runs = [original, edited].map { |sorter, _| subclass_witness(sorter, reject_unsorted: false) }
abort runs.inspect unless runs == [[2, false, %i[a z]], [1, true, %i[a z]]]
runs = [original, edited].map { |sorter, _| subclass_witness(sorter, reject_unsorted: true) }
abort runs.inspect unless runs == [[1, :raised], [1, true, %i[a z]]]

bad = ["decl.members.inject(:private)", "members.dup.inject(:public)", "other.inject(:public)"]
bad.each do |read|
  begin
    SorterUpdates.inspect_bypass(SorterUpdates.bypass.sub("members.inject(:public)", read))
    abort "unrelated edit accepted"
  rescue ArgumentError
    next
  end
end
puts "Direct sorter: equal RBS and JSON on five inputs, #{counts[0]} to #{counts[1]} declaration constructions. Both nested controls differed."
puts "Inherited update dispatched to the subclass initializer. Publication, identity and exceptions differed."

# Exercise every bundled signature separately. Two class aliases hit
# the missing other_decls bucket in the unmodified 4.2.0 sorter too.
def corpus_row(sorter, text)
  decls = RBS::Parser.parse_signature(text).last
  constructions = 0
  unhandled = nil
  trace = TracePoint.new(:call, :raise) do |event|
    if event.event == :call && event.method_id == :initialize && SorterTrace::CLASSES.include?(event.defined_class)
      constructions += 1
    elsif event.event == :raise && event.method_id == :sort_decl
      error = event.raised_exception
      next unless error.is_a?(NoMethodError) && error.name == :<< && error.receiver.nil?
      member = event.binding.local_variable_get(:member)
      buckets = event.binding.local_variable_get(:partitioned)
      unhandled = error if member.is_a?(RBS::AST::Declarations::ClassAlias) && !buckets.key?(:other_decls)
    end
  end
  sorted = trace.enable { decls.map { sorter.sort_decl(_1) } }
  out = StringIO.new
  RBS::Writer.new(out: out).write(sorted)
  [constructions, out.string, sorted.to_json]
rescue NoMethodError => ex
  raise unless unhandled.equal?(ex)
  nil
end

root = SingleEntry::ROOT + "sig"
files = root.glob("**/*.rbs").sort
errors = []
totals = [0, 0]
files.each do |file|
  text = file.read
  before, after = [original, edited].map { |sorter, _| corpus_row(sorter, text) }
  if !before && !after
    errors << file.relative_path_from(root).to_s
    next
  end
  abort "unequal behavior in #{file}" unless before && after && before.drop(1) == after.drop(1) && before.first == 2 * after.first
  totals[0] += before.first
  totals[1] += after.first
end
abort errors.inspect unless errors == %w[ast/ruby/annotations.rbs ast/ruby/members.rbs]
abort totals.inspect unless files.size == 92 && totals == [952, 476]
puts "RBS 4.2.0 signatures: 90 equal RBS/JSON outputs, 952 to 476 declaration constructions. Both sorters failed on two class aliases."

minimal = File.read(File.expand_path("sorter_alias.rbs", __dir__))
[original, edited].each do |sorter, _|
  abort "class alias unexpectedly sorted" unless corpus_row(sorter, minimal).nil?
end
