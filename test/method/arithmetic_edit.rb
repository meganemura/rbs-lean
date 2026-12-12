# frozen_string_literal: true

# Run the pinned editing CLI on a trusted checkout's real shop files.
require "digest"
require "fileutils"
require "json"
require "open3"
require "stringio"
require "tmpdir"

TYDY = File.realpath(ARGV.fetch(0))
ROOT = File.expand_path("../..", __dir__)
BUNDLE = { "BUNDLE_GEMFILE" => File.join(ROOT, "test/observations/Gemfile"), "BUNDLE_FROZEN" => "true" }.freeze
require File.join(TYDY, "lib/tydy")

def bundled(*args, dir: ROOT)
  Bundler.with_unbundled_env do
    Open3.capture3(BUNDLE, RbConfig.ruby, "-S", "bundle", "exec", *args, chdir: dir)
  end
end

def certificate(mode, before, after, sig, *paths)
  bundled("ruby", "script/arithmetic_certificate.rb", mode, "Invoice#payable", before, sig, after, sig, *paths)
end

def verify_edit(before, after, sig, proof_path)
  text, err, status = certificate("issue", before, after, sig)
  abort err unless status.success? && text.include?("inlineLocal_correct") && text.include?("theorem preserves")
  [before, after, sig].each do |path|
    abort "missing digest for #{path}" unless text.include?(Digest::SHA256.file(path).hexdigest)
  end
  File.binwrite(proof_path, text)
  out, err, status = certificate("verify", before, after, sig, proof_path)
  abort err unless status.success? && JSON.parse(out).values_at("status", "sha256") ==
                                        ["verified", Digest::SHA256.hexdigest(text)]
end

def write_edit(cmd, dir, path, expected)
  out = StringIO.new
  status = Tydy::CLI.new(out, $stderr).run([*cmd, "--write", "--checker", "steep", "--root", dir])
  result = JSON.parse(out.string.lines.last).fetch("result")
  abort out.string unless status.zero? && result.values_at("verdict", "proof") == %w[written checked]
  abort "unexpected edit" unless File.read(path) == expected
end

def replay(code)
  scope = Module.new
  scope.module_eval(code)
  scope::Invoice.new
end

shop = File.join(TYDY, "test/fixtures/shop")
original = File.join(shop, "lib/pricing.rb")
signature = File.join(shop, "sig/pricing.rbs")
source = File.read(original)
needle = "    yen + (tax || 0)"
line = source.lines.index { _1.chomp == needle } or abort "missing amount expression"
at = "lib/pricing.rb:#{line + 1}"
extracted = source.sub(needle, "    surcharge = tax || 0\n    yen + (surcharge)")
inlined = source.sub(needle, "    yen + ((tax || 0))")
Dir.mktmpdir("payable") do |dir|
  %w[lib sig].each { Dir.mkdir(File.join(dir, _1)) }
  path = File.join(dir, "lib/pricing.rb")
  sig = File.join(dir, "sig/pricing.rbs")
  FileUtils.cp(original, path)
  FileUtils.cp(signature, sig)
  FileUtils.cp(File.join(shop, "Steepfile"), dir)
  write_edit(["extract-local", at, "tax || 0", "surcharge"], dir, path, extracted)
  abort "changed signature" unless FileUtils.compare_file(signature, sig)
  first_proof = File.join(dir, "Extract.lean")
  verify_edit(original, path, sig, first_proof)
  abort "stale extraction proof example" unless FileUtils.compare_file(first_proof, File.join(ROOT, "test/Payable.lean"))

  saved = File.join(dir, "extracted.rb")
  FileUtils.cp(path, saved)
  write_edit(["inline-local", at], dir, path, inlined)
  abort "changed signature" unless FileUtils.compare_file(signature, sig)
  verify_edit(saved, path, sig, File.join(dir, "Inline.lean"))
  clients = [original, saved, path].map { replay(File.read(_1)) }
  [-10, 0, 200].product([{}, { tax: nil }, { tax: 0 }, { tax: 20 }]).each do |n, kw|
    abort "changed result" unless clients.map { _1.payable(n, **kw) }.uniq.size == 1
  end

  # The proof covers the returned integer. A debugger can still
  # distinguish the binding on a return event.
  locals = clients.first(2).map do |client|
    observed = []
    tracer = TracePoint.new(:return) do |event|
      next unless event.method_id == :payable && event.self.equal?(client)
      observed << event.binding.local_variables.sort
    end
    abort "unexpected payable result" unless tracer.enable { client.payable(200, tax: 20) } == 220
    observed
  end
  abort locals.inspect unless locals == [[%i[tax yen]], [%i[surcharge tax yen]]]

  # Deliberately change the fallback. Both static checkers still pass.
  mutant = extracted.sub("surcharge = tax || 0", "surcharge = tax || 1")
  File.write(path, mutant)
  [["steep", "check", "-j1"],
   ["ruby", "-rscarp", "-e", 'exec(Scarp.command_env, Scarp.executable, "check", "--jobs=1")']].each do |cmd|
    out, err, status = bundled(*cmd, dir:)
    abort "#{out} #{err}" unless status.success?
  end
  out, err, status = certificate("issue", original, path, sig)
  abort err unless status.exitstatus == 1 && out.empty?
  witness = JSON.parse(err).dig("check", "witness")
  abort err unless witness == { "positional" => 0, "before" => 0, "after" => 1 }
  actual = [clients.first, replay(mutant)].map { _1.payable(witness.fetch("positional")) }
  abort actual.inspect unless actual == witness.values_at("before", "after")
  _, err, status = certificate("verify", original, path, sig, first_proof)
  abort err unless status.exitstatus == 1 && JSON.parse(err).fetch("status") == "mismatch"
end
puts "Invoice: issued and replayed both edit proofs, matched 12 CRuby triples, caught a typed fallback change and rejected stale proof bytes."
