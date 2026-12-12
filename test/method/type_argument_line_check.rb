# frozen_string_literal: true

require_relative "../../script/type_argument_line_check"

data = TypeArgumentLineCheck.report
expected = {
  start: { attached: ["map"], trace: [["map", ["::String"]]], errors: [] },
  start_bad: { attached: ["map"], trace: [["map", ["::String"]]], errors: [[6, 25, "Ruby::BlockBodyTypeMismatch"]] },
  close: { attached: [], trace: [], errors: [] },
  outer: { attached: ["keep"], trace: [["keep", ["::String"]]],
           errors: [[5, 6, "Ruby::MethodBodyTypeMismatch"], [6, 11, "Ruby::ArgumentTypeMismatch"]] }
}
data.each do |name, row|
  crlf_errors = name == :start_bad ? [[5, 6, "Ruby::MethodBodyTypeMismatch"]] : []
  raise [name, row].inspect unless row[:lf] == expected.fetch(name) && row[:lifted] == row[:lf] &&
    row[:crlf] == { attached: [], trace: [], errors: crlf_errors } &&
    row[:runtime].first == row[:runtime].last
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeArgumentLineCheck.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentLineCheck.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:start_bad][:lifted] = data[:start_bad][:crlf]
  File.write(path, TypeArgumentLineCheck.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the uncorrected trace to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("compare args_start_bad_lf args_start_bad_lifted") &&
    out.include?("diagnostics_start_bad_lf = diagnostics_start_bad_lifted")
end

puts "Type argument checker replay: four lifted CRLF views matched LF attachment, argument reads and diagnostics."
puts "Moved and detached comments remained distinct. Lean rejected restoring the stock CRLF trace."
