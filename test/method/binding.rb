# frozen_string_literal: true

require_relative "diagnostics"
require_relative "../../script/binding_edit"

def fixture(name)
  File.read(File.join(__dir__, "binding", name))
end

source = fixture("before.rb")
explicit = fixture("keyword.rb")
lost = fixture("positional.rb")
signature = fixture("ticket.rbs")
preserved = BindingEdit.check(source, explicit, signature)
changed = BindingEdit.check(source, lost, signature)
original = { "positional" => { "default" => "jam" }, "keyword" => { "given" => "tea" } }
shifted = { "positional" => { "given" => "tea" }, "keyword" => { "default" => "none" } }
abort preserved.inspect unless preserved[:status] == "preserved" && preserved.dig(:check, "bindings") == original
abort changed.inspect unless changed[:status] == "changed" &&
                             changed.dig(:check, "witness") == { "before" => original, "after" => shifted, "same_values" => false }

# The three exact forms should typecheck. On separate, fixed instrumented
# copies, observe which default expression runs even when values coincide.
def observe(code)
  space = Module.new
  instrumented = code.sub(/data = ("\w+")/, 'data = record(:positional, \1)')
                     .sub(/name: ("\w+")/, 'name: record(:keyword, \1)')
  space.module_eval(instrumented)
  ticket = space::Ticket.new
  events = []
  ticket.define_singleton_method(:record) { |label, value| events << label; value }
  [events, ticket.run]
end

[source, explicit, lost].each do |code|
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/ticket.rbs", signature)
    File.write("#{dir}/ticket.rb", code)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'ticket.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    abort "#{steep} #{scarp}" unless steep.empty? && scarp.empty?
  end
  expected = code == lost ? [[:keyword], "none"] : [[:positional], "tea"]
  abort "unexpected default execution" unless observe(code) == expected
end

# A pair of equal defaults and inputs can hide a different call layout.
equal = [source, lost].map { _1.sub('"jam"', '"tea"').sub('"none"', '"tea"') }
hidden = BindingEdit.check(*equal, signature)
abort "masked default paths" unless equal.map { observe(_1) } == [[[:positional], "tea"], [[:keyword], "tea"]]
abort hidden.inspect unless hidden[:status] == "changed" && hidden.dig(:check, "witness", "same_values")

# Required slots have no defaults. Explicit nil is still a supplied value.
required = explicit.sub('data = "jam", name: "none"', "data, name:").sub('show(name: "tea")', 'show(nil, name: "tea")')
sig = signature.sub("(?String, ?name: String)", "(String?, name: String)")
both = BindingEdit.check(required, required, sig)
abort both.inspect unless both.dig(:check, "bindings", "positional") == { "given" => nil }
[required.sub("nil, ", ""), required.sub(', name: "tea"', ""), required.sub("nil, ", "1, "),
 required.sub('name: "tea"', 'other: "tea"')].each do |candidate|
  report = BindingEdit.check(required, candidate, sig)
  abort report.inspect unless report[:status] == "invalid_call"
end

def reject(before, after, rbs)
  BindingEdit.check(before, after, rbs)
  abort "unsupported input accepted"
rescue ArgumentError
  nil
end

bad_rbs = [
  signature.sub("?String,", "String,"), signature.sub("?name:", "name:"),
  signature.sub("?name:", "?other:"), signature.sub("?name: String", "?name: untyped"),
  signature.sub("?name: String", "?name: String, ?other: String"),
  signature.sub("(?String,", "(*String,"), signature.sub("?name: String", "**String"),
  signature.sub("def show:", "def show: () -> String |"),
  signature.sub("def show:", "alias show run\n  def show:")
]
bad_rbs.each { reject(source, explicit, _1) }
bad_sources = [
  explicit.sub('name: "tea"', '**{name: "tea"}'), explicit.sub('name: "tea"', '{name: "tea"}'),
  explicit.sub('name: "tea"', '"a", "b"'), explicit.sub('name: "tea"', "name: other"),
  explicit.sub('name: "tea"', 'name: "tea", name: "jam"'), explicit.sub('show(name: "tea")', 'show(name: "tea") {}'),
  explicit.sub('show(name: "tea")', 'self.show(name: "tea")'), source.sub('name = "tea"', "name = side_effect"),
  explicit.sub('data = "jam"', 'data = "other"')
]
bad_sources.each { reject(source, _1, signature) }
dynamic = source.sub('data = "jam"', "data = side_effect")
reject(dynamic, dynamic, signature)
puts "Bindings: three typed calls, two default paths, masked change, explicit nil and four invalid calls."
puts "Rejected #{bad_sources.size + bad_rbs.size + 1} unsupported Ruby or RBS declarations and calls."
