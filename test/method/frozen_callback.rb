# frozen_string_literal: true

require "open3"
require "tmpdir"

ROOT = File.expand_path("../..", __dir__)

def run(command, env = {})
  out, err, status = Open3.capture3(env, command, chdir: ROOT)
  abort err unless status.success?
  out
end

generated = File.join(Dir.tmpdir, "frozen-callback-replay.lean")
run("bundle exec ruby script/frozen_callback.rb #{generated}",
  { "BUNDLE_GEMFILE" => File.join(ROOT, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" })
run("lake env lean -DwarningAsError=true #{generated}")

forged = File.read(generated).sub("= .kept", "= .restored")
forged_path = File.join(Dir.tmpdir, "frozen-callback-forged.lean")
File.write(forged_path, forged)
out, err, status = Open3.capture3("lake env lean -DwarningAsError=true #{forged_path}", chdir: ROOT)
text = out + err
abort "a frozen array was restored" if status.success?
abort text unless text.include?("type mismatch") || text.include?("has type")
