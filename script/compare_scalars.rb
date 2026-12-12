# frozen_string_literal: true

# Exercise actual RBS parsing, Lean inclusion, Steep calls and RBS::Test
# membership on each negative answer. Keep both directions identifiable.
require_relative "scalars"

scarp = !!ARGV.delete("--scarp")
abort "Usage: ruby script/compare_scalars.rb [--scarp] [--check]" unless [[], ["--check"]].include?(ARGV)
types = [
  "Integer", "String", "0", "-1", '"s"', '""', "0 | -1", '"s" | ""',
  'Integer | String', 'String | Integer', '0 | "s"', "Integer | 0",
  '(0 | -1) | ("s" | "")', "0 | 0"
]
cases = matrix(types, "s")
results = Scalars.check(cases)
rejected = run_steep(cases, render: ->(s) { s }, control: "s1to0", scarp: scarp)
witnesses = 0
differences = cases.zip(results).count do |c, result|
  steep = !rejected.include?(c[:id])
  witnesses += 1 unless result.fetch("ok")
  agree = result.fetch("ok") || result.fetch("runtime") == { source: true, target: false }
  next false if steep == result.fetch("ok") && agree

  puts "#{c[:source]} -> #{c[:target]} Steep=#{steep} #{result.inspect}"
  true
end
puts "#{cases.size} scalar pairs, #{witnesses} witnesses, #{differences} differences."
if ARGV == ["--check"]
  abort "scalar observations changed" unless [cases.size, witnesses, differences] == [196, 125, 0]
  ["Integer?", "nil", "true", "Integer[String]", "List::Integer", "String trailing", "0 | bool"].each do |text|
    Scalars.atoms(Scalars.parse(text))
    abort "Failed to reject unsupported RBS #{text}"
  rescue RBS::ParsingError, ArgumentError
    next
  end
end
