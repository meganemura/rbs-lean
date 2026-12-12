# frozen_string_literal: true

require_relative "../../script/nested_context"

data = NestedContext.report
{
  bare: [nil, "untyped", "untyped", [], []],
  outer: [nil, "untyped", "::String", [["outer", ["::Array[::String]"]]], []],
  inner: ["String", "::String", "::String", [["inner", ["::Array[::String]"]]], []],
  both: ["String", "::String", "::String", [["outer", ["::Array[::String]"]], ["inner", ["::Array[::String]"]]], []],
  conflict: ["Integer", "::Integer", nil, [["outer", ["::Array[::String]"]], ["inner", ["::Array[::Integer]"]]],
             ["Ruby::ArgumentTypeMismatch"]],
  nonempty: ["String", "::String", "::String", [], []]
}.each do |name, (element, inner, outer, pairs, errors)|
  row = data.fetch(name)
  wrap = "(::Array[#{inner}]) -> ::Array[#{inner}]"
  id = outer && "(::Array[#{outer}]) -> ::Array[#{outer}]"
  raise [name, row].inspect unless row[:element] == element && row[:selected].values_at(:wrap, :id) == [wrap, id] &&
    row[:selected][:consume] == "(::Array[::String]) -> ::Array[::String]" &&
    row[:pairs][:sites].map { _1.values_at(:site, :expanded) } == pairs &&
    row[:errors].map(&:last) == errors && row[:tools] == { steep: errors, scarp: errors } &&
    row[:runtime] == (name == :nonempty ? ["tea"] : [])
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "NestedContextProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, NestedContext.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:outer][:element] = "String"
  File.write(path, NestedContext.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the fabricated nested type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("literal_outer")
end

puts "Nested array context: the outer application kept its type without resolving the inner literal."
puts "The inner application resolved the literal. Lean distinguished missing selection from a selected untyped contract."
