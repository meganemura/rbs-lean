# frozen_string_literal: true

require_relative "../../script/explicit_context"

data = ExplicitContext.report
data.each do |name, rows|
  rows.each do |variant, row|
    element = { bare: nil, string: "String", integer: "Integer" }.fetch(name)
    element = nil if variant == :detached
    array = element ? "::Array[::#{element}]" : "::Array[untyped]"
    read = element ? [["id_value", [array]]] : []
    errors = name == :integer ? ["Ruby::ArgumentTypeMismatch"] : []
    observed_reads = row[:pairs][:sites].map { _1.values_at(:site, :expanded) }
    raise [name, variant, row].inspect unless row[:pairs][:ids] == ["id_value"] &&
      row[:element] == element && row[:selected] == [array, array] && observed_reads == read &&
      row[:tools] == { steep: errors, scarp: errors } && row[:diagnostics].map(&:last) == errors &&
      row[:runtime] == [] && row[:fits] == [true, true]
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ExplicitContextProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, ExplicitContext.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:string][:after][:element] = nil
  File.write(path, ExplicitContext.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the missing literal type to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("annotation_string_after = array_string_after")
end

puts "Explicit context: replayed three real Tydy extractions and preserved each id type application."
puts "The bare or detached array stayed untyped. Both checkers reported the carried Integer mismatch."
