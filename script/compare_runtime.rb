# frozen_string_literal: true

# Compare concrete value membership. Guard the RBS translation separately
# so a dropped optional flag cannot be blamed on the runtime type checker.
gem "prism", "2.1.0"
gem "rbs", "4.2.0"
require "json"
require "open3"
require "rbs"
require "rbs/test"

check_baseline = !!ARGV.delete("--check")
require_relative "../test/observations/baseline" if check_baseline
abort "Usage: ruby script/compare_runtime.rb [--check]" unless ARGV.empty?

env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
check = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                  sample_size: nil, unchecked_classes: [])
output, status = Open3.capture2("lake", "env", "lean", "--run", "script/Values.lean",
                               chdir: File.expand_path("..", __dir__))
abort "membership oracle failed" unless status.success?
cases = output.lines.map { |line| JSON.parse(line, symbolize_names: true) }
expected = %w[Integer String].product([true, false], [false, true], [{}, { id: nil }, { id: 0 }, { id: "s" }])
abort "missing or duplicate cases" unless cases.map { |c| c.fetch_values(:type, :required, :nullable, :row) } == expected

differences = cases.count do |c|
  name, required, nullable, row, accepts = c.fetch_values(:type, :required, :nullable, :row, :accepts)
  text = "{ #{'?' unless required}id: #{name}#{'?' if nullable} }"
  type = RBS::Parser.parse_type(text)
  fields, unused = [type.fields, type.optional_fields]
  fields, unused = unused, fields unless required
  field = fields.fetch(:id)
  abort "unexpected record: #{text}" unless fields.keys == [:id] && unused.empty?
  abort "unexpected value type: #{text}" unless field.to_s == name + (nullable ? "?" : "")
  runtime = check.value(row, type)
  abort "unexpected verdict" unless [true, false].include?(runtime) && [true, false].include?(accepts)
  if required && !nullable && !row.empty?
    abort "failed required control" unless runtime == row[:id].is_a?(Object.const_get(name))
  end
  Baseline.runtime!(name, required, nullable, row, runtime) if check_baseline
  next false if runtime == accepts

  puts "#{text} with #{row.inspect}: RBS::Test=#{runtime}, Lean=#{accepts}"
  true
end
puts "RBS::Test #{RBS::VERSION}: #{differences} differences in #{cases.size} value checks."
abort "expected eight runtime differences" if check_baseline && differences != 8
