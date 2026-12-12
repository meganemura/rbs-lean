# frozen_string_literal: true

require_relative "../../script/array_alias"

data = ArrayAlias.reports
rows = data[:cases]
raise unless rows.size == 12 && data[:runtime].size == 12
raise unless data[:decisions].transform_values { _1.fetch("ok") } ==
  { "int" => true, "wide" => false, "int-copy" => true, "wide-copy" => true }
counter = data[:decisions].fetch("wide")
raise counter.inspect unless counter["failed"] == ["write"] &&
  counter["witness"] == { "before" => [], "index" => 0, "value" => "" }

rows.zip(data[:runtime]).each do |row, observed|
  shared, value, mode = row.values_at(:shared, :value, :mode)
  raise observed.inspect unless observed[:returned] && observed[:shared] == shared
  raise observed.inspect unless observed[:target] == [1, value] &&
    observed[:original] == (shared ? [1, value] : [1])
  raise observed.inspect unless observed[:source_ok] == (!shared || value == 2) &&
    observed[:target_ok] == (mode == :wider || value == 2)
  expected = shared ? (value == 2 ? 2 : "NoMethodError") : 1
  raise observed.inspect unless observed[:result] == expected
end

ordinary = [9, 19].map { [_1, "Ruby::ArgumentTypeMismatch"] }
matching = [29, 39].map { [_1, "Ruby::ArgumentTypeMismatch"] }
hints = (22..57).step(5).map { [_1, "Ruby::TypeArgumentMismatchError"] }
data[:tools].each_value do |tool|
  tool.each do |level, diagnostics|
    expected = level == :default ? ordinary : ordinary + hints
    raise diagnostics.inspect unless diagnostics.map { _1.values_at(:line, :code) }.sort == expected
    diagnostics.each do |d|
      raise d.inspect unless d[:severity] == (d[:line] < 22 ? "ERROR" : "HINT")
    end
  end
end

integer = "::Array[::Integer]"
wide = "::Array[(::Integer | ::String)]"
data[:workers].each do |mode, worker|
  expected = mode == :installed ? ordinary + hints : ordinary + matching
  raise worker["errors"].inspect unless worker["errors"] == expected
  types, selected, checks = worker.values_at("types", "selected", "checks")
  raise unless types.size == 12 && selected.size == 12 && checks.size == 8
  rows.zip(types, selected).each do |row, inferred, method|
    explicit = row[:mode] != :inferred
    intended = row[:mode] == :wider ? wide : integer
    actual = explicit && mode == :installed ? "untyped" : intended
    raise inferred.inspect unless inferred == [integer, actual, actual, actual, "::Integer"]
    raise method.inspect unless method == "(#{actual}) -> #{actual}"
    next unless explicit
    observations = checks.fetch((row[:line] + 1).to_s)
    upper = mode == :installed ? "::Array[U]" : intended
    raise observations.inspect unless observations.size == 1 &&
      observations.first["operands"] == [intended, upper] &&
      observations.first["accepted"] == (mode == :supplied)
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ArrayAliasProbe.lean")
  File.write(path, ArrayAlias.lean(data))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "Array aliases: replayed 12 append operations and 24 contract checks. Three shared writes broke the original array."
puts "Applying U restored both matching-type warnings. The wider concrete element type still allowed the shared counterexample."
