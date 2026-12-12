# frozen_string_literal: true

require_relative "../../script/type_argument_precedence"

data = TypeArgumentPrecedence.report
data.fetch(:clients).each do |row|
  outer = row.fetch(:label) == :data ? "define" : "new"
  opening, terminal, block = row.values_at(:opening, :terminal, :block)
  interior = opening || (terminal && !block)

  attachment = []
  attachment << [4, outer] if opening && (!terminal || block)
  attachment << [5, "pick"] if interior
  attachment << [7, "pick"] if block

  reads = {}
  reads[4] = ["untyped"] if opening && !terminal
  reads[5] = ["::String"] if interior
  reads[7] = ["::Integer"] if block

  diagnostics = interior ? [[5, "Ruby::ArgumentTypeMismatch"]] : []
  raise row.inspect unless row[:attached] == attachment && row[:traces] == reads &&
    row[:tools] == { steep: diagnostics, scarp: diagnostics } && row[:runtime] == ["field"]
end

wrappers = data.fetch(:wrappers)
expected = {
  same_line_array: [], opening_survives_array: [[1, "define"], [2, "pick"]],
  assignment: [[2, "pick"]], return_value: [[3, "pick"]],
  following_line_assertion: [], ordinary_comment: []
}
raise wrappers.inspect unless wrappers == expected

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentPrecedenceProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentPrecedence.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  both = data[:clients].index { _1.values_at(:opening, :terminal, :block).all? }
  data[:clients][both][:traces][4] = ["untyped"]
  File.write(file, TypeArgumentPrecedence.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected a stale method trace to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("outerRead form#{both}")
end

puts "Factory annotation precedence: 16 clients, six wrapper controls and matching Ruby results."
puts "Both checkers diagnosed the revived inner argument. Lean rejected conflating outer attachment and checker use."
