# frozen_string_literal: true

require_relative "sorter_trace"
require "stringio"

def render(decl)
  output = StringIO.new
  RBS::Writer.new(out: output).write([decl])
  output.string
end

def names(decl)
  decl.members.map(&:name)
end

contracts = SorterUpdates.programs.to_h do |name, program|
  klass = RBS::AST::Declarations.const_get(name, false)
  keys = program[:constructor][:readers]
  [klass, [keys, KeywordUpdate.contracts(keys, klass:)]]
end
versions = [true, false].map { |first| SorterTrace.version([first, true]) }

%w[class module].product([%i[z a], %i[a z]]).each do |kind, initial|
  text = <<~RBS
    #{kind} Parent
      class Nested
        def #{initial.first}: () -> void
        def #{initial.last}: () -> void
      end
    end
  RBS
  outputs = versions.map do |sorter, projection|
    input = RBS::Parser.parse_signature(text).last.fetch(0)
    frames = SorterTrace.observe(sorter, input, projection[:lines])
    abort "missing recursive frame" unless frames.size == 2
    child, parent = frames
    abort "missing parent-child link" unless parent.input.equal?(input) && child.input.equal?(input.members.fetch(0))
    frames.each { SorterTrace.check(_1, projection, *contracts.fetch(_1.input.class)) }
    abort "recursive result was not sorted" unless names(child.result) == %i[a z]
    abort "expected a new child" if child.input.equal?(child.result)

    first, second = parent.groups
    old_child = child.input
    new_child = child.result
    selected = projection[:fresh].first ? new_child : old_child
    # The recursive call always returns the updated child to the map.
    abort "recursive result missing" unless first.first.last.fetch(0).equal?(new_child)
    # A stale first argument discards it. Even a fresh second local is
    # computed using the first result, so that choice survives.
    [first[1].last, first.last.last.members, second.first.last, second[1].last, parent.result.members].each do |arr|
      abort "wrong child" unless arr.size == 1 && arr.first.equal?(selected)
    end
    abort "old input changed" unless names(old_child) == initial
    expected = projection[:fresh].first ? %i[a z] : initial
    abort "unexpected order" unless names(parent.result.members.first) == expected
    emitted = render(parent.result)
    reparsed = RBS::Parser.parse_signature(emitted).last.fetch(0)
    abort "writer lost the observation" unless names(reparsed.members.first) == expected
    emitted
  end
  abort "wrong visibility of the difference" unless (outputs.first == outputs.last) == (initial == %i[a z])
end
puts "Nested Sorter: 8 runs, 16 recursive and parent frames, 32 update calls across Class and Module parents."
puts "A stale first argument discarded the returned child. The written RBS distinguished z,a but was byte-identical for a,z."
