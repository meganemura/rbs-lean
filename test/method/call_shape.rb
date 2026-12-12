# frozen_string_literal: true

require_relative "shape_replay"
require_relative "diagnostics"

base = File.read(File.join(__dir__, "binding/ticket.rbs"))
required = File.read(File.join(__dir__, "binding/required_name.rbs"))
changes = [
  [required, base, "keyword_required"],
  [base.sub("?name:", "?title:"), base, "keyword_name"],
  [base.sub("?String,", "String,"), base, "positional_required"],
  [base, base.sub("?String,", "?String?,"), "positional_nil"],
  [base, base.sub("?name: String", "?name: String?"), "keyword_nil"],
  [base.sub("?String,", '?"tea",'), base, "positional_type"],
  [base.sub("?name: String", '?name: "tea"'), base, "keyword_type"],
  [base.sub("-> String", "-> String?"), base, "result"],
  [base, required, nil],
  [base.sub("?String,", "?String?,").sub("-> String", '-> "tea"'), base, nil]
]
signatures = ["class Ticket"]
client = ["class Probe", "  def need_string(x); end", "  def run(ticket)"]
changes.each_with_index do |(replacement, original, reason), i|
  witness = ShapeReplay.compare("Ticket#show", replacement, original, reason)
  next unless witness
  # Both calls use the same concrete argument list. For an expanded
  # result, also demand the previously promised String at the call site.
  args = []
  args << witness.fetch("positional").inspect if witness.key?("positional")
  if (kw = witness["keyword"])
    args << "#{kw.fetch("name")}: #{kw.fetch("value").inspect}"
  end
  [original, replacement].zip(%w[original replacement]).each do |text, side|
    fn = Reader.method_signature(Reader.declarations(text).first, "show")
    signatures << "  def #{side}_#{i}: #{fn}"
    expression = "ticket.#{side}_#{i}(#{args.join(", ")})"
    expression = "need_string(#{expression})" if reason == "result"
    client << "    #{expression}"
  end
  case reason
  when "positional_nil" then abort witness.inspect unless witness.fetch("positional").nil?
  when "keyword_nil" then abort witness.inspect unless witness.fetch("keyword").fetch("value").nil?
  when "result" then abort witness.inspect unless witness.fetch("result").nil?
  end
end

def reject(signature)
  CallShape.parse(signature, "Ticket#show")
  abort "unsupported declaration accepted"
rescue ArgumentError
  nil
end
bad = [
  base.sub("?String,", ""), base.sub(", ?name: String", ""), base.sub("?name:", "?other: String, ?name:"),
  base.sub("?String,", "*String,"), base.sub("?name: String", "**String"),
  base.sub("-> String", "-> untyped"), base.sub("-> String", "-> void"),
  base.sub("-> String", "{ () -> void } -> String"), base.sub("def show:", "def show: () -> String |"),
  base.sub("def show:", "alias show run\n  def show:")
]
bad.each { reject(_1) }
puts "Call shapes: RBS::Test replayed eight witnesses. The adapter checked two compatible changes and rejected #{bad.size} unsupported contracts."

Dir.mktmpdir do |dir|
  Dir.mkdir("#{dir}/sig")
  signatures.concat(["end", "class Probe", "  def run: (Ticket) -> void", "  def need_string: (String) -> void", "end"])
  File.write("#{dir}/sig/ticket.rbs", signatures.join("\n") + "\n")
  File.write("#{dir}/probe.rb", (client + ["  end", "end"]).join("\n") + "\n")
  File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'probe.rb'\nend\n")
  steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
  scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
  codes = %w[InsufficientKeywordArguments UnexpectedKeywordArgument InsufficientPositionalArguments]
  codes += ["ArgumentTypeMismatch"] * 5
  expected = codes.map.with_index { |code, i| ["probe.rb", 5 + i * 2, "Ruby::#{code}"] }
  abort "#{steep} #{scarp}" unless steep == expected && scarp == expected
  puts "Steep and Scarp accepted the eight original calls and rejected their replacements."
end
