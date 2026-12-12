# frozen_string_literal: true

require_relative "../../script/extract_context"

data = ExtractContext.report
{
  empty: ["String", nil, [], [true, true], ["Ruby::UnannotatedEmptyCollection"]],
  nested: [nil, nil, [], [true, true], []],
  nonempty: ["String", "String", ["tea"], [true, false], []]
}.each do |name, (old_element, new_element, runtime, fits, errors)|
  old, new = data.fetch(name).values_at(:before, :candidate)
  raise [name, old, new].inspect unless old[:element] == old_element && new[:element] == new_element &&
    old[:methods] == new[:methods] && old[:tools] == { steep: [], scarp: [] } &&
    new[:tools] == { steep: errors, scarp: errors } &&
    [old, new].all? { _1.values_at(:runtime, :fits) == [runtime, fits] }
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ExtractContextProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, ExtractContext.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:empty][:candidate][:element] = "String"
  File.write(path, ExtractContext.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the false retained hint to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("element_empty_candidate = none")
end

puts "Extracted context: both checkers detected the empty literal's lost context while the consumer type stayed fixed."
puts "The nested empty array stayed untyped. RBS::Test and Lean distinguished empty evidence from a string element."
