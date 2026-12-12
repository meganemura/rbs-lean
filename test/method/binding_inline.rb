# frozen_string_literal: true

# Exercise a trusted checkout. In legacy mode require the historical edit
# that dropped the keyword label. Normally require the corrected form.
require "digest"
require "json"
require "open3"
require "stringio"
require "tmpdir"

legacy = ARGV.delete("--expect-legacy")
abort "Usage: ruby test/method/binding_inline.rb TYDY [--expect-legacy]" unless ARGV.size == 1
require File.join(File.realpath(ARGV.fetch(0)), "lib/tydy")

def observe(source)
  space = Module.new
  space.module_eval(source)
  frames = []
  tracer = TracePoint.new(:call) do |tp|
    next unless tp.method_id == :show && tp.defined_class == space::Ticket
    frames << %i[data name].map { tp.binding.local_variable_get(_1) }
  end
  result = tracer.enable { space::Ticket.new.run }
  abort frames.inspect unless frames.size == 1
  [frames.first, result]
end

def report(original, edited, signature, legacy)
  root = File.expand_path("../..", __dir__)
  env = { "BUNDLE_GEMFILE" => File.join(root, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" }
  out, err, status = Bundler.with_unbundled_env do
    Open3.capture3(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", "script/binding_edit.rb",
                   original, edited, signature, chdir: root)
  end
  abort "#{out} #{err}" unless status.exitstatus == (legacy ? 1 : 0)
  row = JSON.parse(out)
  hashes = { "before" => original, "after" => edited, "rbs" => signature }.transform_values { Digest::SHA256.file(_1).hexdigest }
  abort row.inspect unless row.fetch("sha256") == hashes && row.fetch("status") == (legacy ? "changed" : "preserved")
  row.fetch("check")
end

fixture = File.join(__dir__, "binding")
original = File.join(fixture, "before.rb")
before = File.read(original)
signature = File.read(File.join(fixture, "ticket.rbs"))
expected = File.read(File.join(fixture, legacy ? "positional.rb" : "keyword.rb"))

Dir.mktmpdir("binding") do |dir|
  %w[lib sig].each { Dir.mkdir(File.join(dir, _1)) }
  path = File.join(dir, "lib/ticket.rb")
  sig = File.join(dir, "sig/ticket.rbs")
  File.write(path, before)
  File.write(sig, signature)
  File.write(File.join(dir, "Steepfile"), "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
  out = StringIO.new
  cmd = %w[inline-local lib/ticket.rb:7 --write --checker steep]
  status = Tydy::CLI.new(out, $stderr).run([*cmd, "--root", dir])
  result = JSON.parse(out.string.lines.last).fetch("result")
  abort out.string unless status.zero? && result.values_at("verdict", "proof") == %w[written checked]
  after = File.read(path)
  abort "unexpected output bytes" unless after == expected && File.read(sig) == signature
  check = report(original, path, sig, legacy)
  left = { "positional" => { "default" => "jam" }, "keyword" => { "given" => "tea" } }
  if legacy
    right = { "positional" => { "given" => "tea" }, "keyword" => { "default" => "none" } }
    abort check.inspect unless check.fetch("witness") == { "before" => left, "after" => right, "same_values" => false }
  else
    abort check.inspect unless check.fetch("bindings") == left
  end
  old = observe(before)
  new = observe(after)
  abort "wrong initial frame" unless old == [%w[jam tea], "tea"]
  abort "wrong edited frame" unless new == (legacy ? [%w[tea none], "none"] : old)
  puts "Ticket#show: #{old.inspect} -> #{new.inspect}, #{legacy ? 'lost' : 'preserved'} keyword."
end
