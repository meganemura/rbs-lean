# frozen_string_literal: true

# Parse the method declarations only. Never invoke the Process methods.
require_relative "../../script/method"

abort "Usage: ruby test/method/check.rb [RBS_4_3_0_CORE_PROCESS_RBS]" if ARGV.size > 1

def run(selector, source, target, code)
  executable = File.expand_path("../../script/method.rb", __dir__)
  Dir.mktmpdir do |dir|
    paths = %w[replacement.rbs required.rbs].map { File.join(dir, _1) }
    paths.zip([source, target]).each { |file, bytes| File.binwrite(file, bytes) }
    out, err, status = Open3.capture3(Gem.ruby, executable, selector, *paths)
    abort "#{err} #{out}" unless code == status.exitstatus
    row = JSON.parse(out)
    abort out unless row.fetch("status") == %w[substitutable incompatible unsupported].fetch(code)
    if code == 2
      abort out unless row.keys.sort == %w[reason status]
    else
      abort out unless row.fetch("method") == selector && row.fetch("scope") == "unary_successful_calls_union_of_matching_results"
      abort out unless row.fetch("sha256").values_at("replacement", "required") == paths.map { Digest::SHA256.file(_1).hexdigest }
      row.fetch("check")
    end
  end
end

files = {
  "4.2.0" => [RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("process.rbs"),
              "e133c01c70ce32a83e7bfb578ed2a3515e8d0fab4c90996a6f7e201ba16664bc"],
  "4.3.0" => [ARGV.first, "0a298075b12b732550d76fb840d5352e08f70888b5bebb8364c55912e55ceec7"]
}
selectors = %w[Process.uid= Process.euid= Process.egid=]
old, current = files.map do |version, (path, digest)|
  excerpt = File.read(File.join(__dir__, "process-#{version}.rbs"))
  next excerpt unless path

  abort "unexpected RBS #{version} process.rbs" unless Digest::SHA256.file(path).hexdigest == digest
  text = File.read(path)
  selectors.each do |selector|
    abort "#{selector} changed" unless MethodContract.parse(text, selector) == MethodContract.parse(excerpt, selector)
  end
  text
end

pass = { "ok" => true, "failed" => [] }
missing = { "ok" => false, "failed" => ["argument"], "witness" => { "argument" => "" } }
wrong = { "ok" => false, "failed" => ["result"], "witness" => { "argument" => 0, "result" => "" } }
selectors.each do |selector|
  [old, current].each do |declarations|
    trust = MethodContract.check(selector, declarations, declarations, target_policy: "first")
    abort selector unless trust.fetch(:check) == pass
  end
  abort selector unless run(selector, current, old, 0) == pass
  abort selector unless run(selector, old, current, 1) == missing
  name = selector.split(".").last
  flat = "module Process\n  def self.#{name}: (Integer | String) -> (Integer | String)\nend\n"
  swapped = "module Process\n  def self.#{name}: (Integer) -> String | (String) -> Integer\nend\n"
  abort selector unless run(selector, flat, current, 1) == wrong
  abort selector unless run(selector, swapped, current, 1) == wrong
  abort selector unless run(selector, current, flat, 0) == pass
end

# A second fixture exercises ordinary instance declarations, nullable
# input contravariance, and the distinction between nil and no result.
real = File.read(File.expand_path("../reader/consumer.rbs", __dir__))
name = "ProductCode#describe"
broad = real.sub("(String)", "(String?)")
nullable = real.sub("-> String", "-> String?")
abort name unless run(name, broad, real, 0) == pass
abort name unless run(name, real, broad, 1) == missing.merge("witness" => { "argument" => nil })
abort name unless run(name, nullable, real, 1) == wrong.merge("witness" => { "argument" => "", "result" => nil })
abort name unless run(name, real, nullable, 0) == pass
bad = [
  real + real, real.sub("def describe", "alias describe other\n  def describe"),
  real.sub("def describe", "private\n  def describe"), real.sub("def describe", "def self.describe"),
  real.sub("def describe", "include ::Mixin\n  def describe"),
  real.sub("def describe", "class String\n  end\n  def describe"),
  *["(untyped) -> String", "(String) -> untyped", "(?String) -> String", "(String, Integer) -> String",
    "(String) -> String | ...", "(String) -> String | () -> String", "(String) -> String | (Integer) -> bool",
    "(String) { () -> String } -> String", "(String) -> nil", "(key: String) -> String"].map do |signature|
      real.sub("(String) -> String", signature)
    end
]
bad.each_with_index do |text, i|
  abort "ineffective mutation #{i}" if text == real
  run(name, text, real, 2)
end
# RBS attribute members record the base name even for the implicit setter.
setter = "class T\n  def value=: (Integer) -> Integer\nend\n"
%w[attr_writer attr_accessor].each do |attribute|
  shadow = setter.sub("  def", "  #{attribute} value: String\n  def")
  run("T#value=", shadow, setter, 2)
end
reader_only = setter.sub("  def", "  attr_reader value: String\n  def")
abort "reader shadowed a distinct setter" unless run("T#value=", reader_only, setter, 0) == pass
puts "Unary contracts: 3 version comparisons, 26 decisions and #{bad.size + 2} unsupported declarations."

# This query accepts supplied static types and never evaluates the expression.
choice = File.join(__dir__, "choice.rbs")
[
  ["1", "String", 0, 0, nil],
  ["Integer", "String", 1, 1, { "result" => 0 }],
  ["1", "Integer", 1, 0, { "result" => "s" }],
  ["Integer", "String | Integer", 0, 1, nil],
  ["String", "String", 1, nil, nil],
  ["untyped", "Integer", 2, nil, nil],
  ["1", "String String", 2, nil, nil]
].each do |argument, consumer, code, selected, witness|
  script = File.expand_path("../../script/static_call.rb", __dir__)
  out, err, process = Open3.capture3(Gem.ruby, script, "Choice#pick", choice, argument, consumer)
  abort "#{err} #{out}" unless process.exitstatus == code
  row = JSON.parse(out)
  if code == 2
    abort out unless row.keys.sort == %w[reason status] && row.fetch("status") == "unsupported"
    next
  end
  status = code.zero? ? "accepted" : (selected.nil? ? "no_overload" : "incompatible")
  abort out unless row.fetch("status") == status && row.fetch("sha256") == Digest::SHA256.file(choice).hexdigest
  check = row.fetch("check")
  abort out unless check.fetch("selected") == selected && check["witness"] == witness
end
puts "Static call adapter: 5 decisions, 2 unsupported types."

# The edit question ranges over all previous consumers and has its own
# no-baseline condition, even if the new call would be accepted.
[
  ["1", "Integer", "incompatible", 1, 0, 1, { "result" => 0 }],
  ["Integer", "1", "incompatible", 1, 1, 0, { "result" => "s" }],
  ["2", "Integer", "preserved", 0, 1, 1, nil],
  ["1", "String", "lost_overload", 1, 0, nil, nil],
  ["String", "1", "no_baseline", 2, nil, nil, nil]
].each do |before, after, status, code, previous, selected, witness|
  script = File.expand_path("../../script/static_call.rb", __dir__)
  out, err, process = Open3.capture3(Gem.ruby, script, "--edit", "Choice#pick", choice, before, after)
  abort "#{err} #{out}" unless process.exitstatus == code
  row = JSON.parse(out)
  abort out unless row.fetch("status") == status && row.fetch("sha256") == Digest::SHA256.file(choice).hexdigest &&
                   row.fetch("scope") == "all_previous_static_consumers"
  check = row.fetch("check")
  abort out unless check.fetch("previous") == previous && check.fetch("selected") == selected && check["witness"] == witness
end
puts "Static edits: 5 comparisons including unresolved baseline and lost overload."
