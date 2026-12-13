# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_comment"

data = TypeArgumentComment.report
runtime = { "value" => "same", "events" => %w[same used same] }

%i[before extracted].each do |name|
  row = data.fetch(name)
  raise [name, row[:comments]].inspect unless row[:comments] == %w[String Symbol]
  raise [name, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  raise scarp.inspect unless scarp[:diagnostics] == [] && scarp[:returns] == ["::Symbol", "::Symbol"]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "CommentProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentComment.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the Ruby result and store the comment text as Scarp's return type.
  forged = TypeArgumentComment.lean(data).sub(
    "observedComment observedComment observedResult = .reported",
    "observedComment observedComment observedResult = .kept"
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected the comment stored as the return type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observedComment")
end

puts "Comment text: String stays on the moved call, and Scarp returns ::Symbol."
puts "Lean rejected storing either string in place of the other."
