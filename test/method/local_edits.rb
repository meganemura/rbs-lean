# frozen_string_literal: true

# Run the local edits against the same overlapping Choice declarations
# as overlap.rb. Only evaluate the two exact client bodies built here.
require "json"
require "digest"
require "open3"
require "stringio"
require "tmpdir"
require File.join(File.realpath(ARGV.fetch(0)), "lib/tydy")
require_relative "choice"
require_relative "choice_input"

def client(literal, suffix)
  expression = literal ? "choice.pick(1)" : "key = 1\n    choice.pick(key)"
  "class Client\n  def consume(choice)\n    #{expression}#{suffix}\n  end\nend\n"
end

def observe(text, answer)
  space = Module.new
  space.module_eval(text)
  space::Client.new.consume(Choice.new(answer))
rescue NoMethodError => e
  raise unless e.receiver == answer
  e.name
end

# Use the observation bundle's RBS parser on the exact signatures sent to
# the editing command. Enforce identity of the source and signature before use.
def static_report(sig, a, b, edit: false)
  root = File.expand_path("../..", __dir__)
  env = { "BUNDLE_GEMFILE" => File.join(root, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" }
  options = edit ? ["--edit"] : []
  out, err, status = Bundler.with_unbundled_env do
    Open3.capture3(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", "script/static_call.rb",
                   *options, "Choice#pick", sig, a, b, chdir: root)
  end
  abort "#{out} #{err}" unless [0, 1].include?(status.exitstatus)
  report = JSON.parse(out)
  keys = edit ? %w[before after] : %w[argument consumer]
  abort "different input" unless report.fetch("sha256") == Digest::SHA256.file(sig).hexdigest &&
                                 report.values_at(*keys) == [a, b]
  report.fetch("check")
end

def predict(sig, source, evidence, consumer)
  evidence.verify!(source)
  static_report(sig, evidence.argument, consumer)
end

[true, false].product([true, false]).each do |extract, constrained|
  suffix = constrained ? (extract ? ".upcase" : ".bit_length") : ""
  result_type = constrained ? (extract ? "String" : "Integer") : "(String | Integer)"
  signature = <<~RBS
    class Choice
      def pick: (1) -> String | (Integer) -> Integer
    end
    class Client
      def consume: (Choice) -> #{result_type}
    end
  RBS
  before = client(extract, suffix)
  proposed = client(!extract, suffix)
  ["example", 7].each do |answer|
    original = observe(before, answer)
    expected = case suffix
               when ".upcase" then answer == 7 ? :upcase : "EXAMPLE"
               when ".bit_length" then answer == 7 ? 3 : :bit_length
               else answer
               end
    abort "Ruby outcome changed" unless original == expected && observe(proposed, answer) == original
  end
  Dir.mktmpdir("choice") do |dir|
    %w[sig lib].each { Dir.mkdir(File.join(dir, _1)) }
    path = File.join(dir, "lib/client.rb")
    sig = File.join(dir, "sig/client.rbs")
    File.write(path, before)
    File.write(sig, signature)
    File.write(File.join(dir, "Steepfile"), "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
    # In this fixture a suffix requires the corresponding receiver type.
    # With no suffix the declared return type is the whole requirement.
    consumer = { ".upcase" => "String", ".bit_length" => "Integer", "" => result_type }.fetch(suffix)
    original_input = ChoiceInput.extract(before)
    proposed_input = ChoiceInput.extract(proposed)
    original = predict(sig, File.read(path), original_input, consumer)
    prediction = predict(sig, proposed, proposed_input, consumer)
    abort "original call rejected" unless original.fetch("ok")
    indices = [original, prediction].map { _1.fetch("selected") }
    abort "unexpected selection" unless indices == (extract ? [0, 1] : [1, 0])
    # A changed result loses some hypothetical clients even when this
    # particular client consumes the union and accepts the edit.
    all_consumers = static_report(sig, original_input.argument, proposed_input.argument, edit: true)
    expected = { "ok" => false, "previous" => indices.first, "selected" => indices.last,
                 "failed" => ["result"], "witness" => { "result" => extract ? 0 : "s" } }
    abort all_consumers.inspect unless all_consumers == expected
    predicted = prediction.fetch("ok")
    cmd = extract ? %w[extract-local lib/client.rb:3 1 key] : %w[inline-local lib/client.rb:3]
    out = StringIO.new
    status = Tydy::CLI.new(out, $stderr).run([*cmd, "--write", "--root", dir, "--checker", "steep"])
    rows = out.string.lines.map { JSON.parse(_1) }
    verdict = rows.last.fetch("result").fetch("verdict")
    abort "signature changed" unless File.read(sig) == signature
    abort "static call and edit disagree" unless predicted == (verdict == "written")
    if constrained
      type = extract ? "::Integer" : "::String"
      message = "Type `#{type}` does not have method `#{suffix.delete_prefix(".")}`"
      key = ["lib/client.rb", "Ruby::NoMethod", message].inspect
      abort out.string unless status == 3 && verdict == "not the same, put back" && File.read(path) == before &&
                             rows.any? { _1["difference"] == { "key" => key, "before" => 0, "after" => 1 } }
    else
      abort out.string unless status.zero? && verdict == "written" && File.read(path) == proposed
    end
  end
end
puts "Choice#pick: matched four edit predictions, preserved eight Ruby outcomes, wrote two edits, rolled back two new static errors."

# The contextual node and result types are observations made *after*
# prediction. Neither is used to generate the Lean request.
def contextual(root, source, evidence)
  evidence.verify!(source)
  checker = Tydy::SteepCalls.new(root)
  checker.calls
  [evidence.argument_span, evidence.call_span].map do |range|
    type = checker.type_at("lib/client.rb", *range)
    abort "missing node at #{range.inspect}" unless type
    type.to_s
  end
end

literal = "(1) -> String"
broad = "(Integer) -> Integer"
other = "(2) -> Integer"
orders = {
  literal_first: [[literal, broad], [0, "1", "::String"], [1, "::Integer", "::Integer"]],
  integer_first: [[broad, literal], [0, "::Integer", "::Integer"], [0, "::Integer", "::Integer"]],
  disjoint: [[literal, other], [0, "1", "::String"], [nil, "::Integer", "untyped"]],
  reversed: [[other, literal], [1, "1", "::String"], [nil, "::Integer", "untyped"]]
}
[true, false].each do |inline|
  source = client(inline, "")
  evidence = ChoiceInput.extract(source)
  expected = inline ? ["literal", "1"] : ["isolated_local", "::Integer"]
  abort "unexpected independent input" unless [evidence.origin, evidence.argument] == expected
  orders.each do |order, (clauses, direct, local)|
    Dir.mktmpdir("choice-context") do |dir|
      %w[sig lib].each { Dir.mkdir(File.join(dir, _1)) }
      path = File.join(dir, "lib/client.rb")
      sig = File.join(dir, "sig/client.rbs")
      File.write(path, source)
      File.write(sig, <<~RBS)
        class Choice
          def pick: #{clauses.join(" | ")}
        end
        class Client
          def consume: (Choice) -> (Integer | String)
        end
      RBS
      File.write(File.join(dir, "Steepfile"), "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
      digest = Digest::SHA256.file(sig).hexdigest
      predicted = predict(sig, source, evidence, "Integer | String")
      actual_arg, actual_result = contextual(dir, File.read(path), evidence)
      abort "changed signature" unless digest == Digest::SHA256.file(sig).hexdigest
      expected_index, expected_arg, expected_result = inline ? direct : local
      selected = predicted.fetch("selected")
      observed = [selected, actual_arg, actual_result]
      abort observed.inspect unless observed == [expected_index, expected_arg, expected_result]
      abort predicted.inspect unless predicted.fetch("ok") == !selected.nil?
      puts JSON.generate(order:, source_sha256: evidence.source_sha256, signature_sha256: digest,
                         argument_span: evidence.argument_span, call_span: evidence.call_span,
                         origin: evidence.origin, supplied: evidence.argument, selected:,
                         observed_argument: actual_arg, observed_result: actual_result)
    end
  end
end

def expect_invalid
  yield
  abort "unexpectedly accepted expression"
rescue ArgumentError
  nil
end

original = client(true, "")
bound = client(false, "")
changed_literal = original.sub("pick(1)", "pick(2)")
abort "literal replaced by a constant" unless ChoiceInput.extract(changed_literal).argument == "2"
expect_invalid { ChoiceInput.extract(original).verify!(changed_literal) }
expect_invalid { ChoiceInput.extract(original).verify!(bound) }
expect_invalid { ChoiceInput.extract(original.sub("choice.pick(1)", "1")) }
expect_invalid { ChoiceInput.extract(original.sub("choice.pick(1)", "choice.pick(1)\n    choice.pick(1)")) }
expect_invalid { ChoiceInput.extract(bound.sub("key = 1", "key = 1\n    key = 2")) }
expect_invalid { ChoiceInput.extract(bound.sub("key = 1", "key = unknown")) }
expect_invalid { ChoiceInput.extract(original.sub("pick(1)", "pick(key)")) }
puts "Compared 8 contextual calls and rejected 7 invalid or stale inputs."
