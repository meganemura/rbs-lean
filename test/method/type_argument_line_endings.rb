# frozen_string_literal: true

require_relative "../../script/type_argument_line_endings"

data = TypeArgumentLineEndings.report
expected_runtime = [[[""], ["🍵", "rbs", ""], ["tea"]], ["RuntimeError", nil]]
data.each do |name, row|
  crlf = name.to_s.end_with?("_crlf")
  actual = crlf ? [] : ["map"]
  read = crlf ? [] : [["::String"]]
  raise [name, row].inspect unless row[:runtime] == expected_runtime && row[:tools] == { steep: [], scarp: [] } &&
    row[:attached].map { _1[:name] } == actual && row[:trace].values == read &&
    row[:restored].map { _1[:name] } == ["map"] && row[:lifted] == "$ String" &&
    (row[:stale] == row[:lifted]) == !crlf
end
multibyte = data.fetch(:multibyte_crlf)
raise "missing coordinate differences" unless multibyte.values_at(:byte, :scalar, :comment) == [153, 150, 145]
raise "escaped CR dropped" unless data.fetch(:lone_cr_crlf)[:normalized].include?("text\r.")

Dir.mktmpdir do |dir|
  file = File.join(dir, "LineEndingsProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentLineEndings.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  multibyte[:raw_range] = multibyte[:parser_range]
  File.write(file, TypeArgumentLineEndings.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected stale parser offsets to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("lift chunks_multibyte_crlf")
end

puts "Type argument line endings: matched six source and parser views, including UTF-8 and a lone CR."
puts "CRLF lost the original attachment. A lifted comment restored it in the AST and Lean rejected the stale position."
