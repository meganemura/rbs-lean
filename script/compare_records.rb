# frozen_string_literal: true

# Every counterexample must satisfy the literal on the second field.
require_relative "records"

scarp = !!ARGV.delete("--scarp")
abort "Usage: ruby script/compare_records.rb [--scarp] [--check]" unless [[], ["--check"]].include?(ARGV)
check = ARGV == ["--check"]
shapes = ["Integer", "0 | 1", '"s" | "t"', '0 | "s"'].product([false, true], [false, true]).to_h do |value, opt, nullable|
  [%Q({ #{'?' if opt}id: (#{value})#{'?' if nullable}, kind: "book" }), [value, opt, nullable]]
end
cases = matrix(shapes.keys, "r")
outcomes = Records.check(cases)
rejected = run_steep(cases, render: ->(s) { s }, control: "r1to0", scarp: scarp)
witnesses = static = runtime = 0
cases.zip(outcomes).each do |c, result|
  value, optional, nullable = shapes.fetch(c[:source])
  want, opt, can_nil = shapes.fetch(c[:target])
  steep = !rejected.include?(c[:id])
  if check
    # Pinned static checkers compare value types but disregard key presence.
    compatible = (value == want || (value == "0 | 1" && want == "Integer")) && (!nullable || can_nil)
    abort "static change: #{c}" unless steep == compatible
    abort "model change: #{c}" unless result.fetch("ok") == (compatible && (!optional || opt))
  end
  unless result.fetch("ok")
    witnesses += 1
    row = result.fetch("witness")
    unless row.fetch("kind") == "book" && result.fetch("presence") == { source: true, target: false }
      abort "invalid record witness: #{c.inspect} #{result.inspect}"
    end
    expected = { source: true, target: opt || (can_nil && !row.key?("id")) }
    abort "runtime change: #{c} #{result}" if check && result.fetch("runtime") != expected
    runtime += 1 unless result.fetch("runtime") == result.fetch("presence")
  end
  if result.fetch("ok") != steep
    static += 1
    puts "#{c[:source]} -> #{c[:target]} Steep=#{steep} #{result.inspect}"
  end
end
puts "#{cases.size} record pairs with literals, #{witnesses} witnesses, #{static} static and #{runtime} runtime differences."
exit unless check
abort "record corpus changed" unless [cases.size, witnesses, static, runtime] == [256, 211, 15, 130]

# A nullable value is independent of the key being optional.
query = { id: "nil", source: '{ kind: "book", id: 0 | nil }', target: '{ id: Integer, kind: "book" }' }
result = Records.check([query]).first
abort "lost explicit nil" unless result["witness"] == { "id" => nil, "kind" => "book" } &&
                                   result["presence"] == { source: true, target: false }
["Integer", "{}", "{ id: nil }", "{ age: Integer }", "{ id: 0 | bool }", '{ "id" => String }',
 "{ id: Integer & String }", "{ id: Integer, id: String }", "{ id: Integer } extra"].each do |source|
  Records.check([{ id: "invalid", source:, target: "{ id: Integer }" }])
  abort "failed to reject #{source}"
rescue RBS::ParsingError, ArgumentError
  next
end
