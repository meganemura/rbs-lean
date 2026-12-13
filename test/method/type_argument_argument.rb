# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_argument"

data = TypeArgumentArgument.report
runtime = { "value" => "same", "events" => %w[same used same] }
call = { return_type: "::Symbol", arguments: ["::Symbol"] }

%i[before extracted].each do |name|
  row = data.fetch(name)
  raise [name, row[:comments]].inspect unless row[:comments] == %w[String Symbol]
  raise [name, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  raise scarp.inspect unless scarp[:diagnostics] == [] && scarp[:calls] == [call, call]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ArgumentProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentArgument.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the role value and the return, and store the comment as the argument type.
  forged = TypeArgumentArgument.lean(data).sub(
    "observedComment observedComment observedReturn observedRole = .argument",
    "observedComment observedComment observedReturn observedRole = .kept"
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected the comment stored as the argument type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observedComment")
end

puts "Argument type: the role is ::Symbol, and the comment stays String."
puts "Lean rejected storing String as that argument type."
