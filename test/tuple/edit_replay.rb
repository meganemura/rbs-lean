# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require "stringio"
require File.join(File.realpath(ARGV.fetch(0)), "lib/tydy")

Dir.mktmpdir("tuple-edit") do |dir|
  %w[sig lib].each { Dir.mkdir(File.join(dir, _1)) }
  original = File.join(__dir__, "consume.rb")
  path = File.join(dir, "lib/basket.rb")
  sig = File.join(dir, "sig/basket.rbs")
  contract = File.read(File.join(__dir__, "consume.rbs")).sub("::Count", "::Text").sub("(String) -> void", "(Integer | String) -> void")
  File.write(path, File.read(original))
  File.write(sig, contract)
  File.write(File.join(dir, "Steepfile"), "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
  out = StringIO.new
  status = Tydy::CLI.new(out, $stderr).run([*%w[inline-local lib/basket.rb:10 --write --checker steep], "--root", dir])
  result = JSON.parse(out.string.lines.last).fetch("result")
  abort out.string unless status.zero? && result.fetch("verdict") == "written" && File.read(sig) == contract
  abort File.read(path) unless File.read(path) == File.read(File.join(__dir__, "inlined.rb"))
  root = File.expand_path("../..", __dir__)
  env = { "BUNDLE_GEMFILE" => File.join(root, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" }
  report, success = Bundler.with_unbundled_env do
    Open3.capture2e(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", "script/tuple_edit.rb",
                    "Basket#publish", original, path, sig, chdir: root)
  end
  abort report unless success.success? && JSON.parse(report).fetch("status") == "preserved"
  puts "Checked the array and delivered element on the written inline-local."
end
