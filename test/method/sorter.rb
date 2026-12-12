# frozen_string_literal: true

require_relative "sorter_trace"

abort "update test/Sorter.lean" unless File.read(File.expand_path("../Sorter.lean", __dir__)) == SorterUpdates.proof

source = SorterUpdates::SOURCE
versions = [true, false].repeated_permutation(2).map { SorterTrace.version(_1) }

SorterUpdates.programs.each do |name, program|
  keys = program[:constructor][:readers]
  contracts = KeywordUpdate.contracts(keys, klass: RBS::AST::Declarations.const_get(name, false))
  label = name == "Interface" ? "_Sample" : "Sample"
  versions.each do |sorter, projection|
    input = RBS::Parser.parse_signature("#{name.downcase} #{label}\n  def z: () -> void\n  def a: () -> void\nend\n").last.first
    frames = SorterTrace.observe(sorter, input, projection[:lines])
    abort "unexpected flat trace" unless frames.size == 1 && frames.first.input.equal?(input)
    names = SorterTrace.check(frames.first, projection, keys, contracts)
    abort "unexpected fixture ordering" unless names == (projection[:fresh].last ? %i[a z] : %i[z a])
  end
end
bad = ["decl.update(members: _ = other)", "decl.update(members: _ = members.dup)",
       "decl.update(members: _ = decl.name)", "decl.update(other: _ = members)",
       "decl.update(members: _ = members) { nil }", "other.update(members: _ = members)",
       "decl.update(members: _ = members); decl = nil"]
bad.each do |other|
  begin
    SorterUpdates.sender(source.sub("decl.update(members: _ = members)", other))
    abort "accepted unrelated edit"
  rescue ArgumentError
    next
  end
end
puts "Sorter: verified 3 update projections, 12 sorts and 24 calls with receivers, arguments and results."
puts "Flat fixtures exposed a stale first argument only in the intermediate result. Rejected #{bad.size} other edits."
