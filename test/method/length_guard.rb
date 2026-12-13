# frozen_string_literal: true

require "open3"
require "tmpdir"

ROOT = File.expand_path("../..", __dir__)

def run(command, env = {})
  out, err, status = Open3.capture3(env, command, chdir: ROOT)
  abort err unless status.success?
  out
end

generated = File.join(Dir.tmpdir, "length-guard-replay.lean")
run("bundle exec ruby script/length_guard.rb #{generated}",
  { "BUNDLE_GEMFILE" => File.join(ROOT, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" })
run("lake env lean -DwarningAsError=true #{generated}")

forged = File.read(generated).sub("= .unreachable", "= .reachable")
forged_path = File.join(Dir.tmpdir, "length-guard-forged.lean")
File.write(forged_path, forged)
out, err, status = Open3.capture3("lake env lean -DwarningAsError=true #{forged_path}", chdir: ROOT)
text = out + err
abort "an empty array passed the guard" if status.success?
abort text unless text.include?("type mismatch") || text.include?("has type")
