# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_instantiation"

data = TypeArgumentInstantiation.report
runtime = { "value" => "same", "events" => ["same"] }
mismatch = "Ruby::MethodBodyTypeMismatch"

%w[String Symbol].each do |comment|
  row = data.fetch(comment)
  raise [comment, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  message = scarp[:diagnostics].map { _1[:message] }.join("\n")
  raise [comment, scarp[:diagnostics]].inspect unless scarp[:diagnostics].map { _1[:code] } == [mismatch] &&
    message.include?("declared as type `T`") && message.include?("`::Symbol`")
  call = scarp[:calls]
  expected_return = "::#{comment}"
  raise [comment, call].inspect unless call == [{ return_type: expected_return, arguments: ["::Symbol"] }]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "InstantiationProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentInstantiation.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the role value and the other comment's return type.
  forged = TypeArgumentInstantiation.lean(data).sub(
    "judge observedString observedRole observedSymbol observedRole = .returned",
    "judge observedString observedRole observedSymbol observedRole = .kept"
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected the kept return to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observedSymbol")
end

puts "Instantiated return: String prints ::String and Symbol prints ::Symbol."
puts "Lean rejected keeping one return for the other while the role stays same."
