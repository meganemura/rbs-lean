# frozen_string_literal: true

require_relative "../../script/type_argument_header"

data = TypeArgumentHeader.report
expected = {
  default_early: ["outer"], default_last: [], default_noparen: [], mixed_same: ["body"],
  singleton_default_early: ["outer"], singleton_receiver_one: [], singleton_receiver_early: ["host"],
  singleton_receiver_w_args: ["host"], singleton_receiver_empty: ["host"],
  superclass: [], same_class_line: ["body"], singleton_class: ["host"],
  class_path: [], module_path: [], keyword_default: [], factory_in_default: []
}
data.fetch(:controls).each do |name, row|
  raise [name, row].inspect unless row[:actual].map { _1[:name] } == expected.fetch(name)
end

data.fetch(:clients).each do |name, row|
  early = name.to_s.end_with?("_early")
  installed = name.to_s.start_with?("variable_")
  errors = early && !installed ? ["Ruby::ArgumentTypeMismatch"] : []
  owner = installed ? "new" : "pick"
  raise row.inspect unless row[:tools].values.all? { _1 == errors } &&
    row[:actual].map { _1.fetch(:name) } == (early ? [owner] : [])
  raise row.inspect unless row[:runtime] == (installed ? [["S"], ["T", "S"], true] : %w[x y])
  if early
    call = row[:trace].fetch(row[:comments].first.first)
    expected_type = installed ? "(?nil) -> ::Set[::String]" : "(::String) -> ::String"
    raise call.inspect unless call[:arguments] == ["::String"] && call[:after] == expected_type
  else
    raise row.inspect unless row[:trace].empty?
  end
end

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentHeaderProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentHeader.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:clients][:variable_early][:scopes].find { _1[:line] }[:line] -= 1
  File.write(file, TypeArgumentHeader.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected stale header scope to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("eligible variable_early_scopes") && out.include?('["new"]')
end

puts "Type argument headers: checked sixteen selector controls and four default argument variants."
puts "The installed Set constructor changed type without changing either checker's verdict. Lean rejected a stale parameter span."
