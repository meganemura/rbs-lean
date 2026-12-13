# frozen_string_literal: true

require_relative "../../script/index_order"

data = IndexOrder.report
{
  effectful: [:recorded, :original, ["te", %w[receiver offset]]],
  forced: [:recorded, :extracted, ["t", %w[offset receiver]]],
  literal: [:literal, :original, ["t", ["offset"]]],
  extracted: [:literal, :extracted, ["t", ["offset"]]]
}.each do |name, (receiver, mode, runtime)|
  row = data.fetch(name)
  raise [name, row].inspect unless row[:source].values_at(:receiver, :mode) == [receiver, mode] &&
    row[:runtime] == runtime && row[:tools] == { steep: [], scarp: [] } &&
    row[:call] == data[:effectful][:call] && row[:call][:selected] == :range &&
    row[:call][:expression] == "(::String | nil)"
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "IndexOrderProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, IndexOrder.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  data[:forced][:runtime] = data[:effectful][:runtime]
  File.write(path, IndexOrder.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the false event order to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_forced")
end

puts "Index evaluation: reproduced the effectful receiver that Tydy refused and the literal control it wrote."
puts "Lean checked the observed event order and distinguished values under the same range declaration."
