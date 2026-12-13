# frozen_string_literal: true

# The store xs[1] = 1 needs length 1 to avoid a nil pad.
# return if xs.length < 1 provides that length. The empty array
# is then unreachable. Without the guard it is the witness.
require "json"
require "open3"
require "tmpdir"
require "fileutils"

ROOT = File.expand_path("..", __dir__)
CHECKOUT = "/agent/repos/scarp/target/debug/scarp"

def attempt(scores, name, xs)
  copy = xs.dup
  begin
    result = scores.public_send(name, copy)
    { "result" => result, "array" => copy, "exit" => "ok" }
  rescue NoMethodError => error
    { "result" => nil, "array" => copy, "exit" => "NoMethodError", "name" => error.name }
  end
end

def scarp
  Dir.mktmpdir("length-guard") do |dir|
    FileUtils.mkdir_p(File.join(dir, "sig"))
    File.write(File.join(dir, "sig/gap.rbs"), File.read(File.join(ROOT, "test/array/sig/gap.rbs")))
    File.write(File.join(dir, "gap.rb"), File.read(File.join(ROOT, "test/array/gap.rb")))
    File.write(File.join(dir, "Steepfile"), "target :app do\n  signature \"sig\"\n  check \"gap.rb\"\nend\n")
    out, err, status = Open3.capture3(CHECKOUT, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
    abort err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
    file = JSON.parse(out).fetch("files").find { _1["path"] == "gap.rb" }
    file.fetch("diagnostics").map { _1.fetch("code") }
  end
end

scope = Module.new
scope.module_eval(File.read(File.join(ROOT, "test/array/gap.rb")))
scores = scope::Scores.new
abort attempt(scores, "update", []).inspect unless attempt(scores, "update", []) == {
  "result" => nil, "array" => [nil, 1], "exit" => "NoMethodError", "name" => :bit_length
}
abort attempt(scores, "update", [2]).inspect unless attempt(scores, "update", [2]) == {
  "result" => 2, "array" => [2, 1], "exit" => "ok"
}
abort attempt(scores, "update_if_nonempty", []).inspect unless attempt(scores, "update_if_nonempty", []) == {
  "result" => 0, "array" => [], "exit" => "ok"
}
abort attempt(scores, "update_if_nonempty", [2]).inspect unless attempt(scores, "update_if_nonempty", [2]) == {
  "result" => 2, "array" => [2, 1], "exit" => "ok"
}
abort scarp.inspect unless scarp.empty?

File.write(ARGV.fetch(0), <<~LEAN)
  import Rbs.LengthGuard
  namespace LengthGuardReplay
  open Rbs.LengthGuard
  example : needed 1 = 1 := by decide
  example : judge 1 1 = .unreachable := guard_covers_the_store
  example : judge 0 1 = .reachable := empty_reaches_the_open_store
  end LengthGuardReplay
LEAN
