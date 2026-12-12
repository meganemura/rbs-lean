# frozen_string_literal: true

require_relative "scalars"

# On this corpus the only literals are 0, 1 and "s". The two remaining
# samples represent integers and strings unequal to any listed literal.
def compare(cases, scarp)
  results = Scalars.check(cases)
  rejected = run_steep(cases, render: ->(s) { s }, control: "m0to1", scarp: scarp)
  env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
  runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                     sample_size: nil, unchecked_classes: [])
  sets = cases.flat_map { |c| c.values_at(:source, :target) }.uniq.to_h do |s|
    type = Scalars.parse(s)
    [s, [0, 1, "s", -1, "other"].select { |v| runtime.value(v, type) }]
  end
  differences = []
  cases.zip(results).each do |c, result|
    src = sets.fetch(c[:source])
    dst = sets.fetch(c[:target])
    ok = result.fetch("ok")
    abort "membership disagreement: #{c} #{result}" unless (src - dst).empty? == ok
    if c[:source].include?("&") || c[:target].include?("&")
      unless result.fetch("source_empty") == src.empty? && result.fetch("target_empty") == dst.empty?
        abort "emptiness disagreement: #{c} #{result}"
      end
    end
    abort "invalid witness: #{c} #{result}" unless ok || result.fetch("runtime") == { source: true, target: false }
    next if rejected.include?(c[:id]) != ok
    differences << c.merge(ok:, empty: src.empty?, sample: src.first)
  end
  puts "#{cases.size} calls, #{results.count { |r| !r.fetch("ok") }} replayed witnesses, " \
       "#{differences.size} static differences (#{differences.count { |d| d[:empty] }} empty sources)."
  differences
end

# Enumerate deletions in the RBS AST, preserving operand order. Collapse
# singleton operations. Reparse and recheck every candidate in one batch.
def projections(type)
  return [type] unless type.is_a?(RBS::Types::Intersection) || type.is_a?(RBS::Types::Union)

  first, *rest = type.types.map { |t| [nil, *projections(t)] }
  first.product(*rest).filter_map do |choices|
    kept = choices.compact
    next if kept.empty?
    kept.one? ? kept.first : type.class.new(types: kept, location: nil)
  end.uniq(&:to_s)
end

def reduce(differences, scarp)
  groups = differences.map do |d|
    src, dst = d.values_at(:source, :target).map { |s| projections(Scalars.parse(s)).map(&:to_s) }
    src.product(dst)
  end
  cases = groups.flatten(1).uniq.each_with_index.map { |(s, t), i| { id: "p#{i}", source: s, target: t } }
  cases << { id: "m0to1", source: "Integer", target: "String" }
  found = compare(cases, scarp).to_h { |c| [c.values_at(:source, :target), c] }
  minima = groups.zip(differences).map do |pairs, original|
    candidates = pairs.filter_map { |pair| found[pair] }.select do |d|
      d.values_at(:ok, :empty) == original.values_at(:ok, :empty)
    end
    abort "lost original discrepancy #{original}" if candidates.empty?
    candidates.min_by { |d| [d[:source].size + d[:target].size, d[:source], d[:target]] }
  end
  minima.uniq.each { |d| puts "Reduced: #{d[:source]} -> #{d[:target]} Lean=#{d[:ok]} sample=#{d[:sample].inspect}" }
end

scarp = !!ARGV.delete("--scarp")
shrink = ARGV.delete("--reduce")
abort "Usage: ruby script/compare_intersections.rb [--scarp] [--reduce] [--check]" unless [[], ["--check"]].include?(ARGV)
types = [
  "Integer", "String", "0", "1", '"s"', "0 | 1", "Integer | String", "Integer & String",
  "0 & 1", "Integer & 0", "Integer & (0 | 1)", "(Integer | String) & String",
  "(0 | 1) & (1 | String)", "(Integer & String) | 0", "Integer & 0 & String", 'String & ("s" | 1)',
  "(Integer & (0 | String)) | 1", "(0 | String) & (1 | Integer)"
]
differences = compare(matrix(types, "m"), scarp)
differences.each { |d| puts "#{d[:id]} #{d[:source]} -> #{d[:target]} Lean=#{d[:ok]} sample=#{d[:sample].inspect}" }
if ARGV == ["--check"]
  expected = %w[
    m7to2 m7to3 m7to4 m7to5 m7to8 m7to9 m7to10 m7to12 m7to14 m7to15
    m8to1 m8to4 m8to7 m8to11 m8to14 m8to15 m12to3 m13to2 m13to5 m13to9 m13to10
    m14to3 m14to4 m14to8 m14to15 m15to4 m16to5 m16to10 m17to2 m17to5 m17to9 m17to10 m17to13
  ]
  abort "intersection observations changed" unless differences.map { |d| d[:id] } == expected && differences.all? { |d| d[:ok] }
end
reduce(differences, scarp) if shrink && !differences.empty?
