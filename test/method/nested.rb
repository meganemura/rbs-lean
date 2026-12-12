# frozen_string_literal: true

require_relative "diagnostics"
require_relative "../../script/nested_call"

LITERAL = File.read(File.join(__dir__, "nested/client.rb"))
LOCAL = LITERAL.sub("sink.accept(choice.pick(1))", "key = 1\n    sink.accept(choice.pick(key))")
SIGNATURE = File.read(File.join(__dir__, "nested/client.rbs"))

def slice(bytes, span)
  bytes[span.first...span.last]
end

def verify(source, signature, consumer, direct)
  report = NestedCall.check(source, signature)
  input, sink, producer = report.values_at(:input, :sink, :producer)
  arg = direct ? "1" : "key"
  abort report.inspect unless report.fetch(:source_sha256) == Digest::SHA256.hexdigest(source) &&
                              report.fetch(:sha256) == Digest::SHA256.hexdigest(signature) &&
                              report.fetch(:client) == "Client#consume" &&
                              report.fetch(:method) == "Choice#pick" &&
                              report.fetch(:consumer) == consumer &&
                              sink.values_at(:receiver, :selector, :position) == ["sink", "Sink#accept", 1] &&
                              producer.values_at(:receiver, :selector, :position) == ["choice", "Choice#pick", 0] &&
                              slice(signature, sink.fetch(:receiver_type_span)) == "::Sink" &&
                              slice(signature, producer.fetch(:receiver_type_span)) == "::Choice" &&
                              slice(signature, sink.fetch(:parameter_span)) == consumer &&
                              slice(source, producer.fetch(:span)) == "choice.pick(#{arg})" &&
                              slice(source, sink.fetch(:span)) == "sink.accept(choice.pick(#{arg}))" &&
                              slice(source, input.fetch(:span)) == arg &&
                              slice(source, input.fetch(:literal_span)) == "1" &&
                              input.fetch(:origin) == (direct ? "literal" : "isolated_local") &&
                              report.fetch(:argument) == (direct ? "1" : "::Integer")
  result = report.fetch(:check)
  ok = consumer != (direct ? "Integer" : "String")
  expected = { "selected" => direct ? 0 : 1, "ok" => ok, "failed" => ok ? [] : ["result"] }
  expected["witness"] = { "result" => direct ? "s" : 0 } unless ok
  abort result.inspect unless result == expected
  result.fetch("ok")
end

["String", "Integer", "String | Integer"].product([true, false]) do |consumer, direct|
  signature = SIGNATURE.sub("accept: (String)", "accept: (#{consumer})")
  source = direct ? LITERAL : LOCAL
  prediction = verify(source, signature, consumer, direct)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/client.rbs", signature)
    File.write("#{dir}/client.rb", source)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'client.rb'\nend\n")
    expected = prediction ? [] : [["client.rb", direct ? 3 : 4, "Ruby::ArgumentTypeMismatch"]]
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    abort "#{consumer} #{direct}: #{steep} #{scarp}" unless steep == expected && scarp == expected
  end
end

# Swap positions and rename both receiver variables, classes and calls.
changed = LITERAL.sub("choice, sink", "out, item").sub("sink.accept(choice.pick", "out.write(item.read")
rbs = SIGNATURE.sub("::Choice, ::Sink", "::Dest, ::Origin").sub("Choice", "Origin").sub("Sink", "Dest")
               .sub("pick", "read").sub("accept", "write")
report = NestedCall.check(changed, rbs)
abort report.inspect unless report.fetch(:sink).values_at(:selector, :position) == ["Dest#write", 0] &&
                            report.fetch(:producer).values_at(:selector, :position) == ["Origin#read", 1] &&
                            report.fetch(:check).fetch("ok")

def reject(source, signature)
  abort "unchanged negative case" if source == LITERAL && signature == SIGNATURE
  NestedCall.check(source, signature)
  abort "unexpected acceptance: #{source} #{signature}"
rescue ArgumentError
  nil
end

invalid_sources = [
  LITERAL.sub("sink.accept", "other.accept"), LITERAL.sub("sink.", "sink&."),
  LITERAL.sub("sink.accept", "out = sink.clone\n    out.accept"),
  LITERAL.sub("sink.accept", "choice = sink\n    sink.accept"),
  LITERAL.sub("sink.accept", "sink = 1\n    sink.accept"),
  LITERAL.sub("pick(1)", "pick = 1"), LITERAL.sub("pick(1)", "pick(1) {}"),
  LITERAL.sub("pick(1)", "pick(1, 2)"), LITERAL.sub("sink.accept", "choice.accept"),
  LITERAL.sub("pick(1)", "pick(key)"), LITERAL.sub("choice, sink", "choice, sink = nil"),
  LOCAL.sub("key = 1", "key = 1\n    key = 2"), LOCAL.sub("key = 1", "key = choice"),
  LOCAL.sub("key = 1", "key = 1 # : 1"), LITERAL.sub("choice, sink", "sink, choice")
]
invalid_sources.each { reject(_1, SIGNATURE) }
invalid_signatures = [
  SIGNATURE.sub("::Sink", "Sink"), SIGNATURE.sub("::Sink", "untyped"), SIGNATURE.sub("::Sink", "::Missing"),
  SIGNATURE.sub("::Sink", "::Sink?"), SIGNATURE.sub("accept: (String)", "accept: (untyped)"),
  SIGNATURE.sub("accept: (String)", "accept: (String) -> void | (Integer)"),
  SIGNATURE.sub("def accept", "alias accept write\n  def accept"),
  SIGNATURE.sub("def accept", "def accept: (Integer) -> void\n  def accept"),
  SIGNATURE.sub("def accept", "include _Other\n  def accept"),
  SIGNATURE.sub("def accept", "private\n  def accept"),
  SIGNATURE.sub("accept: (String)", "accept: (String, Integer)"),
  SIGNATURE.sub("::Sink) -> void", "::Sink) -> Integer"),
  SIGNATURE + "class Sink\nend\n"
]
invalid_signatures.each { reject(LITERAL, _1) }
puts "Nested clients: 6 predictions matched Steep and Scarp, checked swapped receivers and rejected #{invalid_sources.size + invalid_signatures.size} unsupported inputs."
