# frozen_string_literal: true

require_relative "../../script/validate_use"

rows = ValidateUse.rows
strict = UseMapCheck::STRICT
expected = {
  wildcard: [:moved, strict ? :empty_wildcard : :moved],
  early_alias: [:moved, strict ? :empty_wildcard : :missing],
  late_alias: [:preserved, strict ? :empty_wildcard : :missing],
  explicit: [:missing, :missing],
  plain: [:preserved, :preserved],
  unused: [:dangling, :dangling],
  shadowed: [:dangling, :missing],
  combined: [:both, strict ? :empty_wildcard : :both]
}
edits = ValidateUse.edits(rows)
raise edits.inspect unless edits == expected.transform_values { |sibling, empty| { sibling:, empty: } }
rows.each_value do |states|
  states.each_value do |row|
    raise row.inspect unless (row[:validation] == :ok) == !row[:target].nil?
    raise row.inspect unless (row[:validation] == :empty_wildcard) == (row[:binding] == :build_error)
  end
end
# In the shadowed case the effective binding and the method type stay
# unchanged, but the original explicit import now has a missing target.
shadow = rows[:shadowed][:sibling]
raise shadow.inspect unless shadow[:explicit] == %w[::Lib::Gone ::Lib::Other] &&
  shadow[:binding] == "::Lib::Other" && shadow[:method_type] == "() -> ::Lib::Other?"
raise unless rows[:unused][:sibling][:binding].nil?
raise unless rows[:combined][:sibling][:method_type] == "() -> ::Gone?"

Dir.mktmpdir do |dir|
  path = File.join(dir, "ValidateUse.lean")
  File.write(path, ValidateUse.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
counts = edits.values.flat_map(&:values).tally
puts "RBS #{RBS::VERSION} validated 24 snapshots. 16 edit outcomes #{counts.inspect}"
