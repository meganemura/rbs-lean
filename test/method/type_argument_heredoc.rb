# frozen_string_literal: true

require_relative "../../script/type_argument_heredoc"

data = TypeArgumentHeredoc.report
expected = { plain: [], quoted: ["inner"], ordinary: [], factory: [], opener: ["outer"], literal: [] }
data.fetch(:cases).each do |name, row|
  raise row.inspect unless row[:actual].map { _1[:name] } == expected.fetch(name)
end
raise "literal string contained a Ruby comment" unless data[:cases][:literal][:comments].empty?
raise "lost ordinary Ruby comments" unless data[:cases][:opener][:comments].sort == [[1, "String"], [2, "Integer"]]
raise "missing control" unless data[:cases][:plain][:sites].map { _1[:name] } == ["inner"]

original = data[:clients][:original].fetch(:runtime)
raise original unless original.include?("Available commands: ast, annotate, list")
data.fetch(:clients).each do |name, row|
  quoted = name == :quoted
  warnings = quoted ? ["Ruby::UnexpectedTypeArgument"] : []
  raise [name, row].inspect unless row[:actual].map { _1[:name] } == (quoted ? ["join"] : []) &&
    row[:tools].values.all? { _1 == [[], warnings] } &&
    row[:runtime] == original
end

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentRangeProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentHeredoc.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Claim that every enclosing expression extends through the
  # interpolation. This makes the detached comment attach in the model.
  marked = data[:clients][:with_comment]
  send = marked[:sites].find { _1[:name] == "join" }
  widened = marked[:frames].select { TypeArgumentHeredoc.blocked?(send, _1) }
  raise "missing clipped frame" if widened.empty?
  widened.each { _1[:last] = send[:line] }
  File.write(file, TypeArgumentHeredoc.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the wider expression span to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("eligible with_comment_frames")
end

puts "Type argument ranges: matched six interpolation controls and three installed RBS CLI banner variants."
puts "Both checkers reported an unexpected argument only in the quoted version. Lean rejected widened ancestor ranges."
