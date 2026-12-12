# frozen_string_literal: true

require_relative "../../script/guarded_array"
hook = ARGV == ["--hook"]
if hook
  ENV["RBS_TEST_TARGET"] = "Scores"
  ENV["RBS_TEST_OPT"] = "-I #{File.join(__dir__, "sig").dump}"
  ENV["RBS_TEST_LOGLEVEL"] = "error"
  require "rbs/test/setup"
end
require_relative "gap"

signature = File.read(File.join(__dir__, "sig/gap.rbs"))
source = File.read(File.join(__dir__, "gap.rb"))
decl = Reader.declarations(signature)
type = Reader.parameter(decl, "Scores", "update").to_s
req = { id: "scores", source: type, target: type, access: "assign" }
zero, one = GenericArray.check([0, 1].map { req.merge(id: _1.to_s, index: _1) })
abort unless zero.fetch("ok") && one.fetch("failed") == ["gap"]
empty = one.fetch("witness").fetch("before")
abort unless empty == [] && Scores.new.update([2]) == 2
guarded = Scores.new
[[[], 0, []], [[2], 2, [2, 1]], [[2, 3], 2, [2, 1]]].each do |before, result, after|
  abort unless guarded.update_if_nonempty(before) == result && before == after
end
abort unless guarded.clear_and_update([]) == 0
{ update: empty, clear_and_update: [2], clear_alias_and_update: [2] }.each do |method, input|
  begin
    guarded.public_send(method, input)
    abort "expected an exception after padding"
  rescue (hook ? RBS::Test::Tester::TypeError : NoMethodError) => error
    if hook
      raise unless error.message.include?("ArgumentTypeError") && error.message.include?("Scores##{method}")
      error = error.cause
    end
    raise unless error.is_a?(NoMethodError) && error.name == :bit_length && error.receiver.nil? && input == [nil, 1]
  end
end

{
  update: [0, false],
  update_if_nonempty: [1, true],
  clear_and_update: [0, false],
  clear_alias_and_update: [0, false]
}.each do |method, expected|
  row = GuardedArray.check("Scores##{method}", source, signature)
  abort row.inspect unless row.fetch("index") == 1 && row.values_at("minimum", "ok") == expected
end

unknown = source.sub("same_array.clear", "process(same_array)")
begin
  GuardedArray.check("Scores#clear_alias_and_update", unknown, signature)
  abort "expected an unsupported call"
rescue ArgumentError => error
  raise unless error.message == "unsupported statement before indexed write"
end

puts hook ? "RBS::Test detected the mutated argument with NoMethodError as cause." : "CRuby observed nil in Array[Integer]."
unless hook
  require_relative "comment_block"
  require_relative "steep_send"
  require_relative "indexed_assignment"
  require_relative "safe_navigation"
end
