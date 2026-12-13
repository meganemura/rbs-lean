# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_mismatch"

data = TypeArgumentMismatch.report
runtime = { "value" => "same", "events" => ["same"] }
message = TypeArgumentMismatch::MESSAGE

%w[String Symbol].each do |comment|
  row = data.fetch(comment)
  raise [comment, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  diag = scarp[:diagnostics]
  raise [comment, diag].inspect unless diag == [{ code: "Ruby::MethodBodyTypeMismatch", message: message }]
  raise message.inspect if message.include?("::String")
  expected = { return_type: "::#{comment}", arguments: ["::Symbol"] }
  raise [comment, scarp[:calls]].inspect unless scarp[:calls] == [expected]
end

names = TypeArgumentMismatch.named(message)
raise names.inspect unless names == { body: "::Symbol", declared: "T" }

Dir.mktmpdir do |dir|
  path = File.join(dir, "MismatchProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentMismatch.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the role value and read the message body as the String call's return.
  forged = TypeArgumentMismatch.lean(data).sub(
    "judge observedString observedRole observedBody observedRole = .returned",
    "judge observedString observedRole observedBody observedRole = .kept"
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected the message body as the call return to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observedBody")
end

puts "Mismatch message: both comments name the body ::Symbol and the declaration T."
puts "Lean rejected reading that body as the String call's return."
