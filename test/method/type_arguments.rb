# frozen_string_literal: true

require_relative "../../script/type_arguments"

data = TypeArguments.report
rows = data[:rows]
raise unless rows.size == 10 && data[:runtime] == [["bit_length", "s"]] * 10
raise unless data[:types].size == rows.size && data[:parsed].keys.sort == (3..19).step(2).to_a &&
  data[:trace].keys.sort == data[:parsed].keys.sort

missing_lines = [5, 7, 15, 19]
errors = [2, 4, 10, 12, 14, 18].map { [_1, "Ruby::NoMethod", "ERROR"] }
hints = missing_lines.map { [_1, "Ruby::InsufficientTypeArgument", "HINT"] }
data[:tools].each do |checker, tool|
  tool.each do |level, diagnostics|
    actual = diagnostics.map { _1.values_at(:line, :code, :severity) }
    expected = level == :default ? errors : errors + hints
    raise [checker, actual].inspect unless actual.sort == expected.sort
  end
end

rows.zip(data[:types]).each do |row, call|
  line = row[:line]
  missing = missing_lines.include?(line)
  raise call.inspect unless call[:owner] == "::Hash.try_convert" &&
    call[:declaration] == "[K, V] (::hash[K, V] hash) -> ::Hash[K, V]"
  if row[:text]
    slots = row[:slots]
    raise slots.inspect unless slots.size == 2 && slots.first[:comma] == !missing && !slots.last[:comma]
    args = slots.map { TypeArguments.resolved(_1[:type]) }
    raise args.inspect unless args.last == "::String"
    trace = data[:trace].fetch(line)
    raise trace.inspect unless trace[:arguments] == args.take(missing ? 1 : 2) &&
      trace[:substitution] == (missing ? nil : args) && trace[:after] == call[:selected]
  else
    args = ["::Integer", "::String"]
  end
  key, value = missing ? ["untyped", "untyped"] : args
  result = "::Hash[#{key}, #{value}]"
  raise call.inspect unless call[:result] == result && call[:fetched] == value &&
    call[:selected] == "(::hash[#{key}, #{value}]) -> #{result}"
end

# In (Integer), String the span ends just before the closing parenthesis.
# The comma inside Hash[Integer, String] is part of the first type.
raise unless rows[2][:slots].map { _1[:span] } == [[1, 8], [11, 17]]
raise unless rows[8][:slots].first[:source] == "Hash[Integer, String]"

Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeArgumentsProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArguments.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # A stale separator observation should change the predicted list.
  rows[2][:slots].first[:comma] = true
  File.write(path, TypeArguments.lean(data))
  _, _, status = Open3.capture3(*command)
  raise "accepted a stale separator" unless status.exitstatus == 1
end
puts "Hash.try_convert: Lean replayed nine explicit lists and rejected a stale separator. All ten calls failed on bit_length."
puts "Both CLIs reported six call errors. Four first-argument groups replaced the error with an arity hint."
