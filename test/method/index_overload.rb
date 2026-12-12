# frozen_string_literal: true

require_relative "../../script/index_overload"

data = IndexOverload.report
observations = data.fetch(:cases)
runtime = [[[""], ["🍵", "rbs", ""], ["tea"]], ["RuntimeError", nil]]
{
  range: [[:range], :range, [:range], [true, true, true], [], "(::String | nil)"],
  index: [[:index], :index, [:index], [false, false, false], [], "(::String | nil)"],
  mixed: [[:range, :index], nil, %i[index range regexp substring], [true, true, true],
          ["Ruby::UnresolvedOverloading"], "untyped"]
}.each do |name, (inputs, chosen, clauses, fits, errors, expression)|
  row = observations.fetch(name)
  raise [name, row].inspect unless row.values_at(:declared, :input, :map_input) == [inputs, inputs, inputs] &&
    row[:selected] == chosen && row[:clauses].map { _1[:kind] } == clauses &&
    row[:ranges_fit] == fits && row[:tools] == { steep: errors, scarp: errors } &&
    row[:expression] == expression && row[:map_result] == "::Array[::String]" &&
    row[:runtime] == runtime &&
    row[:pairs][:sites].map { _1.values_at(:site, :expanded) } == [[MapSpecialization::CALL_ID, ["::String"]]]
end
raise "different Ruby index results expected" unless data.values_at(:witness, :fits) == [%w[t te], [true, true]]

Dir.mktmpdir do |dir|
  path = File.join(dir, "IndexOverloadProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, IndexOverload.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  observations[:range][:selected] = :index
  observations[:mixed][:selected] = :range
  File.write(path, IndexOverload.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the fabricated selections to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("select input_range = chosen_range") && out.include?("select input_mixed = chosen_mixed")
end

puts "String indexing: distinct core overloads returned the same type under a preserved map application."
puts "A union covered by two clauses selected neither. Both checkers and Lean rejected the mixed selection."
