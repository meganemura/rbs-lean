# frozen_string_literal: true

# Run the local edits against the same overlapping Choice declarations
# as overlap.rb. Only evaluate the two exact client bodies built here.
require "json"
require "stringio"
require "tmpdir"
require File.join(File.realpath(ARGV.fetch(0)), "lib/tydy")
require_relative "choice"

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
    cmd = extract ? %w[extract-local lib/client.rb:3 1 key] : %w[inline-local lib/client.rb:3]
    out = StringIO.new
    status = Tydy::CLI.new(out, $stderr).run([*cmd, "--write", "--root", dir, "--checker", "steep"])
    rows = out.string.lines.map { JSON.parse(_1) }
    verdict = rows.last.fetch("result").fetch("verdict")
    abort "signature changed" unless File.read(sig) == signature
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
puts "Choice#pick: preserved eight Ruby outcomes, wrote two edits, rolled back two new static errors."
