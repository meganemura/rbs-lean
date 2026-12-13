# frozen_string_literal: true

require "open3"
require "tmpdir"

ROOT = File.expand_path("../..", __dir__)

def run(command, env = {})
  out, err, status = Open3.capture3(env, command, chdir: ROOT)
  abort err unless status.success?
  out
end

generated = File.join(Dir.tmpdir, "mismatch-place-replay.lean")
run("bundle exec ruby script/mismatch_place.rb #{generated}",
  { "BUNDLE_GEMFILE" => File.join(ROOT, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" })
run("lake env lean -DwarningAsError=true #{generated}")

forged = File.read(generated).sub("= .elsewhere", "= .onDefinition")
forged_path = File.join(Dir.tmpdir, "mismatch-place-forged.lean")
File.write(forged_path, forged)
out, err, status = Open3.capture3("lake env lean -DwarningAsError=true #{forged_path}", chdir: ROOT)
text = out + err
abort "a call range passed" if status.success?
abort text unless text.include?("is false") && text.include?("onDefinition")
