# frozen_string_literal: true

require "json"
require "digest"
require "open3"
require "stringio"
require "tmpdir"
require File.join(File.realpath(ARGV.fetch(0)), "lib/tydy")

# Use the pinned RBS adapter on the exact pre-edit and proposed bytes.
# No method selectors or expression types are passed across this boundary.
def forecast(path, signature)
  root = File.expand_path("../..", __dir__)
  env = { "BUNDLE_GEMFILE" => File.join(root, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" }
  out, err, status = Bundler.with_unbundled_env do
    Open3.capture3(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", "script/nested_call.rb",
                   path, signature, chdir: root)
  end
  abort "#{out} #{err}" unless [0, 1].include?(status.exitstatus)
  report = JSON.parse(out)
  abort report.inspect unless report.fetch("source_sha256") == Digest::SHA256.file(path).hexdigest &&
                              report.fetch("sha256") == Digest::SHA256.file(signature).hexdigest &&
                              report.fetch("check").fetch("ok") == status.success?
  report
end

literal = File.read(File.join(__dir__, "nested/client.rb"))
local = literal.sub("sink.accept(choice.pick(1))", "key = 1\n    sink.accept(choice.pick(key))")
base = File.read(File.join(__dir__, "nested/client.rbs"))
[true, false].product([true, false]).each do |extract, narrow|
  consumer = narrow ? (extract ? "String" : "Integer") : "String | Integer"
  signature = base.sub("accept: (String)", "accept: (#{consumer})")
  original, proposed = extract ? [literal, local] : [local, literal]
  Dir.mktmpdir("nested-choice") do |dir|
    %w[sig lib].each { Dir.mkdir(File.join(dir, _1)) }
    path = File.join(dir, "lib/client.rb")
    proposal = File.join(dir, "proposal.rb")
    sig = File.join(dir, "sig/client.rbs")
    File.write(path, original)
    File.write(sig, signature)
    File.write(proposal, proposed)
    File.write(File.join(dir, "Steepfile"), "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
    before = forecast(path, sig)
    after = forecast(proposal, sig)
    File.delete(proposal)
    abort before.inspect unless before.fetch("check").fetch("ok")
    abort after.inspect unless after.fetch("check").fetch("ok") == !narrow
    cmd = extract ? %w[extract-local lib/client.rb:3 1 key] : %w[inline-local lib/client.rb:3]
    out = StringIO.new
    status = Tydy::CLI.new(out, $stderr).run([*cmd, "--write", "--root", dir, "--checker", "steep"])
    rows = out.string.lines.map { JSON.parse(_1) }
    verdict = rows.last.fetch("result").fetch("verdict")
    abort "changed signature" unless File.read(sig) == signature
    if after.fetch("check").fetch("ok")
      abort out.string unless status.zero? && verdict == "written" && File.read(path) == proposed
    else
      differences = rows.filter_map { _1["difference"] }
      result = extract ? "Integer" : "String"
      message = "Cannot pass a value of type `::#{result}` as an argument of type `::#{consumer}`"
      key = ["lib/client.rb", "Ruby::ArgumentTypeMismatch", message].inspect
      expected = ["error call", key].map { { "key" => _1, "before" => 0, "after" => 1 } }
      abort out.string unless status == 3 && verdict == "not the same, put back" && File.read(path) == original &&
                             differences.sort_by { _1.fetch("key") } == expected.sort_by { _1.fetch("key") }
    end
  end
end
puts "Nested clients: matched two rollbacks on the sink parameter and two writes with a union."
