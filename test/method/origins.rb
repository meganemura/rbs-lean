# frozen_string_literal: true

require_relative "diagnostics"
require_relative "../../script/nested_call"

BASE = File.read(File.join(__dir__, "nested/aliases.rb"))
SIG = File.read(File.join(__dir__, "nested/aliases.rbs"))

# These stubs record object identity even when the contracts coincide.
# Execute only this test's own fixed client variants.
class Choice
  def pick(x)
    raise unless x == 1
    "literal"
  end
end

class Sink
  def accept(value)
    raise unless value == "literal"
    self
  end
end

class Other < Sink
end

def observe(source, second, position)
  scope = Module.new
  scope.module_eval(source)
  first = Sink.new
  [second.new, first].each do |other|
    arguments = [Choice.new, first, other]
    actual = scope::Client.new.consume(*arguments)
    abort "wrong receiver" unless actual.equal?(arguments.fetch(position))
    break unless second == Sink
  end
end

def compare(source, signature, expected)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/client.rbs", signature)
    File.write("#{dir}/client.rb", source)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'client.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    abort "#{steep} #{scarp}" unless steep == expected && scarp == expected
  end
end

[true, false].product([true, false]) do |early, same_type|
  source = early ? BASE : BASE.sub("saved = sink\n    sink = other", "sink = other\n    saved = sink")
  signature = same_type ? SIG.sub("::Other", "::Sink") : SIG
  report = NestedCall.check(source, signature)
  position = early ? 1 : 2
  copies = [[:saved, :sink], [:sink, :other]]
  expected = early || same_type
  abort report.inspect unless report.fetch(:copies) == (early ? copies : copies.reverse) &&
                              report.fetch(:parameters) == %i[choice sink other] &&
                              report.dig(:sink, :position) == position &&
                              report.dig(:sink, :receiver) == "saved" &&
                              report.fetch(:consumer) == (expected ? "String" : "Integer") &&
                              report.dig(:check, "ok") == expected
  unless expected
    abort report.inspect unless report.dig(:check, "witness") == { "result" => "s" }
  end
  observe(source, same_type ? Sink : Other, position)
  compare(source, signature, expected ? [] : [["client.rb", 5, "Ruby::ArgumentTypeMismatch"]])
end

# A longer chain on both receivers plus the previous isolated local.
extended = BASE.sub("saved.accept(choice.pick(1))", <<~BODY.chomp)
  out = saved
  src = choice
  choice = other
  key = 1
  out.accept(src.pick(key))
BODY
result = NestedCall.check(extended, SIG)
abort result.inspect unless result.dig(:sink, :position) == 1 && result.dig(:producer, :position) == 0 &&
                            result.dig(:input, :origin) == "isolated_local" &&
                            result.dig(:check, "witness") == { "result" => 0 }

def reject(statement)
  source = BASE.sub("saved = sink", statement)
  NestedCall.check(source, SIG)
  abort "accepted #{statement}"
rescue ArgumentError
  nil
end
[
  "saved = unknown", "saved = saved", "saved = sink.dup",
  "saved = sink if other", "saved = (sink = other)", "saved = 1",
  "saved = sink\n    missing = missing", "saved, sink = sink, other"
].each { reject(_1) }
puts "Origins: 4 predictions matched Steep and Scarp, 6 CRuby identity checks, two copied receivers and 8 rejections."

# Replay only fixed programs on the same arguments. A shared reference can
# hide a stale inline that is visible with two distinct sinks of one class.
def client(source)
  scope = Module.new
  scope.module_eval(source)
  scope::Client.new
end

inlined = File.read(File.join(__dir__, "nested/inlined.rb"))
same = SIG.sub("::Other", "::Sink")
[
  [BASE, inlined, SIG, true, false],
  [BASE, inlined, same, true, true],
  [BASE.sub("    sink = other\n", ""), inlined.sub("    sink = other\n", ""), same, false, true],
  [BASE.sub("sink = other", "sink = sink"), inlined.sub("sink = other", "sink = sink"), same, false, true]
].each do |original, proposed, signature, changed, fits|
  edit = NestedCall.edit(original, proposed, signature)
  expected = if changed
               { "ok" => false, "failed" => ["positions"], "witness" => { "before" => [1, 0], "after" => [2, 0] } }
             else
               { "ok" => true, "failed" => [], "positions" => [1, 0] }
             end
  abort edit.inspect unless edit.fetch(:check) == expected && edit.dig(:before, :check, "ok") &&
                            edit.dig(:after, :check, "ok") == fits
  compare(proposed, signature, fits ? [] : [["client.rb", 4, "Ruby::ArgumentTypeMismatch"]])
  first = Sink.new
  [signature == SIG ? Other.new : Sink.new, first].each do |other|
    args = [Choice.new, first, other]
    previous = client(original).consume(*args)
    current = client(proposed).consume(*args)
    abort "unexpected receiver" unless previous.equal?(first) && current.equal?(changed ? other : first)
    break if signature == SIG
  end
end

def reject_edit(source, signature = SIG)
  NestedCall.edit(BASE, source, signature)
  abort "accepted a changed call shape"
rescue ArgumentError
  nil
end
reject_edit(inlined.sub("pick(1)", "pick(2)"))
reject_edit(inlined.sub("choice, sink, other", "choice, other, sink"))
reject_edit(inlined.sub("sink.accept", "sink.send_value"),
            SIG.sub("def accept: (Integer)", "def send_value: (Integer)"))
reject_edit(inlined.sub("sink.accept", "x = 1\n    sink.accept").sub("pick(1)", "pick(x)"))
puts "Origin edits: 4 proposed inlines checked by Steep and Scarp, 7 CRuby pairs and 4 rejected shape changes."
