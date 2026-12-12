# frozen_string_literal: true

require_relative "../../script/index_extraction"

data = IndexExtraction.report
before, after, changed = data.fetch(:cases).values_at(:before, :after, :changed)
raise "original range selection changed" unless before[:call] == after[:call] &&
  before[:call][:selected] == :range && changed[:call][:selected] == :index
same_static_result = data[:cases].values.all? do |row|
  row[:call][:expression] == "(::String | nil)" && row[:tools] == { steep: [], scarp: [] }
end
raise "different static result" unless same_static_result
raise "different CRuby result" unless [before, after, changed].map { _1[:runtime] } == %w[te te t]
raise "wrong delimiter positions" unless before[:syntax].values_at(:opening, :closing) == [32, 38] &&
  after[:syntax].values_at(:opening, :closing) == [50, 56] &&
  changed[:syntax].values_at(:opening, :closing) == [46, 52]

Dir.mktmpdir do |dir|
  path = File.join(dir, "IndexExtractionProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, IndexExtraction.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  after[:syntax][:opening] = before[:syntax][:opening]
  changed[:call][:selected] = after[:call][:selected]
  File.write(path, IndexExtraction.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected stale delimiter and selection claims to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("opening_after") && out.include?("selected_after ≠ selected_changed")
end

puts "String index extraction: replayed Tydy's actual edit and transported both bracket delimiters."
puts "The changed argument kept the result type but changed the selected declaration and returned text."
