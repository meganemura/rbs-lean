# frozen_string_literal: true

require_relative "../../script/array_convert"

data = ArrayConvert.reports
core = data[:table].fetch(:core)
raise core.inspect unless core == [
  "[A < ::Array[U], U] (A array) -> A",
  "[U] (::array[U] ary) -> ::Array[U]?",
  "(untyped) -> ::Array[untyped]?"
]
calls = data.fetch(:calls)
raise unless calls.size == 20 && calls.count { _1[:u] } == 12
ordinary_errors = [13, 16].map { [_1, "Ruby::ArgumentTypeMismatch"] }
all_hints = (1..12).map { [_1, "Ruby::TypeArgumentMismatchError"] }
data[:tools].each do |checker, tool|
  tool.each do |level, diagnostics|
    expected = level == :default ? ordinary_errors : all_hints + ordinary_errors
    raise [checker, diagnostics].inspect unless diagnostics.map { _1.values_at(:line, :code) }.sort == expected
    diagnostics.each do |d|
      raise d.inspect unless d[:severity] == (d[:line] <= 12 ? "HINT" : "ERROR")
    end
  end
end

data[:workers].each do |mode, worker|
  checks, trace, types = worker.values_at("checks", "trace", "types")
  raise unless types.size == calls.size && checks.keys.map(&:to_i).sort == (1..12).to_a && trace.keys == checks.keys
  errors = ordinary_errors.dup
  calls.zip(types).each do |row, actual|
    line, owner, arg, u = row.values_at(:line, :owner, :arg, :u)
    raise actual.inspect unless actual["owner"] == "::#{owner}.try_convert"
    type = arg.gsub(/\w+/) { "::#{_1}" }
    index = 0
    if u
      # Explicit two-argument calls commit to the first declaration even
      # when its failed comparison results in an untyped method signature.
      bound = mode == :supplied ? "::Array[::#{u}]" : "::Array[U]"
      comparison = checks.fetch(line.to_s).fetch(0)
      accepted = mode == :supplied && arg == "Array[#{u}]"
      raise comparison.inspect unless comparison["operands"] == [type, bound] &&
        comparison["accepted"] == accepted && comparison["prefix"].empty?
      result = accepted ? type : "untyped"
      selected = "(#{result}) -> #{result}"
      observation = trace.fetch(line.to_s)
      raise observation.inspect unless observation["arguments"] == [type, "::#{u}"] &&
        observation["substitution"] == [result, "::#{u}"] && observation["after"] == selected
      errors << [line, "Ruby::TypeArgumentMismatchError"] unless accepted
    elsif arg.start_with?("Array[")
      result = type
      selected = "(#{type}) -> #{type}"
    elsif owner == "Plain"
      selected = nil
      result = "untyped"
    elsif arg == "Box"
      index = 1
      result = "(::Array[::String] | nil)"
      selected = "(::array[::String]) -> #{result}"
    else
      index = 2
      result = "(::Array[untyped] | nil)"
      selected = "(untyped) -> #{result}"
    end
    raise [row, actual].inspect unless actual.values_at("declaration", "selected", "result") == [core[index], selected, result]
  end
  raise worker["errors"].inspect unless worker["errors"] == errors.sort
end

raise unless data[:observed].map { _1[:line] } == [7, 8, 9, 10, 11, 12, 17, 18, 19, 20]
data[:observed].each do |entry|
  row = calls.fetch(entry[:line] - 1)
  arg, u = row.values_at(:arg, :u)
  if u
    raise entry.inspect unless entry[:source] && entry[:upper] == (arg == "Array[#{u}]")
  end
  case arg
  when "String" then raise entry.inspect unless entry[:value].nil? && !entry[:same]
  when "Box"
    raise entry.inspect unless entry[:value] == ["s"] && !entry[:same] && entry[:same_conversion] && entry[:calls] == 1
  else
    raise entry.inspect unless entry[:same] && entry[:value] == ArrayConvert::INPUTS.fetch(arg)
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "ArrayConvertProbe.lean")
  File.write(path, ArrayConvert.lean(data))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "Array.try_convert: replayed 36 upper comparisons and six RBS::Test examples. Supplying later U recovered four array types."
puts "Eight ordinary calls exercised all three core overloads. CRuby retained the input arrays and the result of Box#to_ary."
