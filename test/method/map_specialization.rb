# frozen_string_literal: true

require_relative "../../script/map_specialization"

data = MapSpecialization.report
diagnostics = { original: [], changed: [], narrow: [], narrow_changed: ["Ruby::NoMethod"] }
data.each do |name, row|
  failures = diagnostics.fetch(name)
  external_contract_fits = !%i[changed narrow_changed].include?(name)
  site = row[:observed][:sites]
  raise [name, row].inspect unless row[:tools] == { steep: failures, scarp: failures } &&
    row[:ranges_fit] == [external_contract_fits] * 3 && site.size == 1 &&
    site.first.values_at(:site, :payload, :expanded) == [MapSpecialization::CALL_ID, "String", ["::String"]]
end

expected = {
  original: [[[""], ["🍵", "rbs", ""], ["tea"]], ["RuntimeError", nil]],
  narrow: [[["0"], ["0", "2", "6"], ["0"]], ["99"]]
}
{ original: :changed, narrow: :narrow_changed }.each do |before_name, after_name|
  before, after = data.values_at(before_name, after_name)
  raise "unexpected runtime result" unless before[:runtime] == expected.fetch(before_name) &&
    before[:runtime] == after[:runtime]
  raise "expected a changed block argument only" unless before[:contract].drop(1) == after[:contract].drop(1) &&
    before[:contract].first != after[:contract].first
end

Dir.mktmpdir do |dir|
  file = File.join(dir, "MapSpecializationProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, MapSpecialization.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:changed][:contract] = data[:original][:contract]
  File.write(file, MapSpecialization.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the stale block type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_changed")
end

puts "Array#map specialization: stable explicit String and Array[String], changed instantiated block argument."
puts "Both checkers flagged the narrow client. RBS::Test rejected the altered dependency and Lean rejected a stale contract."
