# frozen_string_literal: true

require_relative "../../script/type_argument_owner"

data = TypeArgumentOwner.report
corpus = data.fetch(:corpus)
expected = { "rbs" => ["4.2.0", 109, 7, 8], "steep" => ["2.1.0", 142, 17, 36] }
corpus.each do |gem, inventory|
  files = inventory.fetch(:files)
  counts = [inventory.fetch(:version), inventory.fetch(:scanned), files.size, files.sum { _1[:comments].size }]
  raise [gem, counts].inspect unless counts == expected.fetch(gem)
  files.each { raise _1[:file] unless _1[:actual].size == _1[:comments].size }
end

expected_controls = {
  nested: ["out"], siblings: %w[one two], chain: ["finish"], safe: ["apply"],
  operators: [], detached: [], shifted_end: [], after_scope: ["run"], utf8: %w[touch apply]
}
data.fetch(:controls).each do |name, row|
  raise row.inspect unless row[:actual].map { _1.fetch(:name) } == expected_controls.fetch(name)
end
raise "selector after a multibyte literal" unless data[:controls][:utf8][:actual].last[:column] == 21

data.fetch(:boundary).each_value do |row|
  raise row.inspect unless row[:comments].size == 1 && row[:actual].empty? &&
    row[:sites].any? { _1[:name] == "outer" && _1[:line] == row[:comments].first.first }
end

expected_clients = {
  original: ["map", "::Array[::String]", []],
  start: ["map", "::Array[::String]", []],
  close: [nil, "::Array[::String]", []],
  inner: ["map", "::Array[::String]", []],
  outer: ["keep", "::String", %w[Ruby::ArgumentTypeMismatch Ruby::MethodBodyTypeMismatch]],
  start_bad: ["map", "::Array[::String]", ["Ruby::BlockBodyTypeMismatch"]],
  close_bad: [nil, "::Array[(::String | ::Integer)]", ["Ruby::MethodBodyTypeMismatch"]]
}
data.fetch(:clients).each do |name, row|
  owner, type, errors = expected_clients.fetch(name)
  raise row.inspect unless row.fetch(:actual).map { _1.fetch(:name) } == [owner].compact &&
    row.fetch(:type) == type && row.fetch(:tools).values.all? { _1 == errors } &&
    row.fetch(:arguments) == (owner ? [["::String"]] : [])
  outcome = name.to_s.end_with?("_bad") ? %w[NoMethodError upcase] : ["RuntimeError", nil]
  raise row.inspect unless row.fetch(:runtime) == [[[""], ["🍵", "rbs", ""], ["tea"]], outcome]
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeArgumentOwnerProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentOwner.lean(data))
  out, err, result = Open3.capture3(*command)
  abort out + err unless result.success?

  # The type list is identical. Lie about the receiving call after the
  # formatting edit and require the kernel to reject that observation.
  data[:clients][:outer][:actual].first[:name] = "map"
  File.write(path, TypeArgumentOwner.lean(data))
  out, err, result = Open3.capture3(*command)
  raise "expected stale ownership to fail: #{out}#{err}" unless result.exitstatus == 1 &&
    out.include?('names 6 outer = ["map"]')
end

puts "Type argument ownership: checked 44 installed comments, nine syntax controls and seven Buffer#lines variants. Four traversal controls differ from the selector model."
puts "Both checkers rejected a transferred argument. Reformatting alone preserved CRuby results and could detach the argument."
