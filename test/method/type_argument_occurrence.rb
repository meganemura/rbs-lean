# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_occurrence"

data = TypeArgumentOccurrence.report
runtime = { "value" => "same", "events" => %w[same used same] }
call = { return_type: "::Symbol", arguments: ["::Symbol"] }

raise data.dig(:before, :comments).inspect unless data.dig(:before, :comments) == %w[String Symbol]
raise data.dig(:extracted, :comments).inspect unless data.dig(:extracted, :comments) == %w[String Symbol]
raise data.dig(:swapped, :comments).inspect unless data.dig(:swapped, :comments) == %w[Symbol String]
raise TypeArgumentOccurrence::SIGNATURE.inspect unless TypeArgumentOccurrence::SIGNATURE.include?("[T] (Symbol, ?Symbol?) -> Symbol")

%i[before extracted swapped].each do |name|
  row = data.fetch(name)
  raise [name, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  raise [name, scarp].inspect unless scarp[:diagnostics] == [] && scarp[:calls] == [call, call]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "OccurrenceProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentOccurrence.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the role value and change the printed argument type.
  forged = TypeArgumentOccurrence.lean(data).sub(
    'observedRole "String" observedReturn observedRole = .argument',
    'observedRole "String" observedReturn observedRole = .kept'
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected a changed argument type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("String")
end

puts "Comment exchange: T is outside the argument and the return, so Scarp's types stay."
puts "Lean rejected a printed type that changed while the role value stayed same."
