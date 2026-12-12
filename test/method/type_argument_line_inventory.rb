# frozen_string_literal: true

require_relative "../../script/type_argument_line_inventory"

data = TypeArgumentLineInventory.report
lf, crlf, lifted, incomplete = data.values_at(:lf, :crlf, :lifted, :incomplete)
expected = [
  ["map", "map", ["::String"]],
  ["left", "right", ["::Symbol", "::String"]],
  ["right", "right", ["::Symbol", "::String"]],
  ["items", "items", ["::Array[::String]", "::Integer"]]
]
%i[lf lifted].each do |name|
  sites = data.fetch(name)[:pairs][:sites]
  raise [name, sites].inspect unless sites.map { _1.values_at(:site, :stored_site, :expanded) } == expected
end
raise "different checker observations" unless lifted.values_at(:asserted, :attached, :errors) ==
  lf.values_at(:asserted, :attached, :errors) && lf[:errors] == [[5, 6, "Ruby::MethodBodyTypeMismatch"]]
assertion = { expression: "result", line: 11, column: 6,
              type: "::Array[(::String | ::Integer)]", operand_type: "::Array[::String]" }
raise lf[:asserted].inspect unless lf[:asserted] == [assertion]
raise crlf.inspect unless crlf[:asserted].empty? && crlf[:attached].empty? &&
  crlf[:pairs][:sites].empty? && crlf[:errors].empty?
raise incomplete.inspect unless incomplete[:asserted] == lf[:asserted] && incomplete[:errors] == lf[:errors] &&
  incomplete[:pairs][:sites].map { _1.values_at(:site, :stored_site, :expanded) } == expected.take(3)
raise "missing comment projections" unless lifted[:spans].map { _1[:line] } == [6, 9, 10, 11] &&
  lifted[:spans].none? { _1[:normalized] == _1[:raw] }
raise "different Ruby results" unless data[:runtime].first == data[:runtime].last &&
  data[:runtime].first == [[[""], ["🍵", "rbs", ""], ["tea"]], ["RuntimeError", nil]]

Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeArgumentLineInventory.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentLineInventory.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  lifted[:pairs][:sites].last[:expanded].reverse!
  lifted[:asserted].clear
  File.write(path, TypeArgumentLineInventory.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected reordered arguments and the dropped assertion to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("compare args_lf args_lifted") && out.include?("assertions_lf = assertions_lifted")
end

puts "Type argument comment inventory: four lifted ranges restored four reads and the neighboring value assertion."
puts "A partial lift kept the diagnostics but dropped a read. Lean rejected reordered arguments and the omitted assertion."
