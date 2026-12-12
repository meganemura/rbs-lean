# frozen_string_literal: true

require_relative "../../script/type_argument_guard"

data = TypeArgumentGuard.report
expected = {
  first: ["define"], interior: [], last: ["inner"], struct: [], root: [],
  qualified: ["inner"], alias: ["inner"], safe: ["inner"], block: ["inner"],
  arg_with_block: [], header_and_body: ["body"], nested: [],
  same_selector: ["inner"], unparenthesized: ["inner"]
}
data.fetch(:cases).each do |name, row|
  raise row.inspect unless row[:actual].map { _1.fetch(:name) } == expected.fetch(name)
end
body = data[:cases].fetch(:header_and_body)
raise body.inspect unless body[:comments] == [[2, "String"], [4, "Integer"]] &&
  body[:guards].map { _1.values_at(:first, :last) } == [[1, 3]]

data.fetch(:clients).each do |name, row|
  final = name.to_s.end_with?("_last")
  data_factory = name.to_s.start_with?("data_")
  errors = final ? ["Ruby::ArgumentTypeMismatch"] * (data_factory ? 2 : 1) : []
  raise row.inspect unless row[:tools].values.all? { _1 == errors } &&
    row[:arguments] == (final ? [["::String"]] : []) &&
    row[:actual].map { _1.fetch(:name) } == (final ? ["pick"] : [])
  members = row.fetch(:fields).map { _1.delete_prefix(":") }
  values = members.each_with_index.to_h { |field, i| [field, "value-#{i}"] }
  raise row.inspect unless row[:runtime] == [members, values, values]
end

data.fetch(:boundary).each_value do |row|
  comments = row.fetch(:comments)
  raise row.inspect unless comments == [[2, "String"]] && row[:actual].empty? &&
    row[:sites].any? { _1.values_at(:name, :line) == ["inner", 2] }
end

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentGuardProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentGuard.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Extending the measured guard past its closing line would delete
  # an argument the checker actually read.
  data[:clients][:data_last][:guards].first[:last] += 1
  File.write(file, TypeArgumentGuard.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected stale interval to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?('= ["pick"]')
end

puts "Type argument guards: checked fourteen selector controls, four installed factory variants and two heredoc boundaries."
puts "Both checkers lost the explicit argument on interior lines. Lean rejected a guard that crossed the closing line."
