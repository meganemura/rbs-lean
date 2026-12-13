# frozen_string_literal: true

# Optional integration test. Run with plain Ruby from trusted checkouts.
# Only the two bundled shops are used. --live boots a copy of the Rails fixture.
require "digest"
require "json"
require "fileutils"
require "open3"
require "tmpdir"

live = ARGV.delete("--live")
abort "Usage: ruby script/reader_split_demo.rb [--live] RAILSCAN_CHECKOUT TYDY_CHECKOUT" unless ARGV.size == 2
railscan, tydy = ARGV.map { |s| File.expand_path(s) }
tydy_locals = File.join(tydy, "verification/locals")
tydy_locals = File.join(tydy, "verification/rename") unless File.file?(File.join(tydy_locals, "split_fixture.rb"))
root = File.expand_path("..", __dir__)
shop = File.join(railscan, "test/fixture/shop")
target = "ProductCode#describe"

def run(root, gemfile, *args, code: 0)
  env = { "BUNDLE_GEMFILE" => File.join(root, gemfile), "BUNDLE_FROZEN" => "true" }
  output, err, status = Open3.capture3(env, RbConfig.ruby, "-S", "bundle", "exec", "ruby", *args, chdir: root)
  abort "#{root}: #{err}#{output}" unless status.exitstatus == code
  output
end

Dir.mktmpdir("reader-split") do |dir|
  # Use the real split-local command on a copy of the trusted fixture.
  transform = <<~'CODE'
    require ARGV.shift
    before = File.binread("test/fixtures/shop/lib/product_code.rb")
    rbs = File.binread("test/fixtures/shop/sig/product_code.rbs")
    after, updated = SplitFixture.split(before, rbs, 7)
    ARGV.zip([before, rbs, after, updated]) { |path, bytes| File.binwrite(path, bytes) }
  CODE
  names = %w[before.rb before.rbs after.rb after.rbs]
  files = names.map { |name| File.join(dir, name) }
  run(tydy, "Gemfile", "-e", transform, File.join(tydy_locals, "split_fixture.rb"), *files)
  facts = File.join(shop, ".railscan/facts.json")
  observations = nil
  if live
    copy = File.join(dir, "shop")
    FileUtils.cp_r(shop, copy)
    run(copy, "Gemfile", File.join(__dir__, "reader_live_shop.rb"), railscan, dir)
    facts = File.join(dir, "facts.json")
    observations = JSON.parse(File.read(File.join(dir, "observations.json")))
    unless observations.fetch("observations").map { |row| row.fetch("value") } == ["paid", nil, nil, nil]
      abort "unexpected Rails observation"
    end
  end
  inputs = [facts, File.join(shop, "sig/railscan/order.rbs"), files[1]]
  checks = %w[status note].map.with_index do |name, code|
    row = run(root, "test/observations/Gemfile", "script/reader.rb", "Order##{name}", target, *inputs, code:)
    JSON.parse(row)
  end
  abort "unexpected status domain" unless checks.first.fetch("status") == "compatible"
  unless checks.last.fetch("status") == "incompatible" &&
         checks.last.fetch("checks").fetch("reader_to_parameter").fetch("counterexample").nil?
    abort "expected nil counterexample"
  end
  proof = run(tydy, "Gemfile", File.join(tydy_locals, "check_split.rb"), "--certificate", target, *files)
  abort "wrong target" unless proof.lines.first.chomp == "-- #{target}"
  names.zip(files).each do |name, path|
    sha = Digest::SHA256.file(path).hexdigest
    abort "certificate digest mismatch" unless proof.lines.include?("-- #{name} SHA256 #{sha}\n")
  end
  checks.each do |check|
    abort "different consumer" unless check.fetch("target") == target
    %w[facts generated consumer].zip(inputs).each do |key, path|
      abort "reader digest mismatch" unless check.fetch("sha256").fetch(key) == Digest::SHA256.file(path).hexdigest
    end
  end
  abort "signature changed" unless File.binread(files[1]) == File.binread(files[3])
  result = { readers: checks, split: { target:, certificate_replayed: true, same_signature: true } }
  if live
    enum = JSON.parse(run(root, "test/observations/Gemfile", "script/enum_writer.rb",
                          "Order#status", *inputs.first(2), code: 1))
    unless enum.fetch("labels") == %w[pending paid shipped] && enum.dig("checks", "keyword", "ok") &&
           enum.dig("checks", "string_key", "witness") == { "written" => "unmapped", "read" => nil } &&
           enum.fetch("sha256") == checks.first.fetch("sha256").slice("facts", "generated")
      abort "unexpected enum transition"
    end
    call = JSON.parse(run(root, "test/observations/Gemfile", "script/enum_call.rb",
                          "Order#status", target, *inputs, code: 1))
    unless call.fetch("static") == checks.first && call.fetch("writes") == enum &&
           call.dig("calls", "keyword", "direct", "ok") &&
           call.dig("calls", "string_key", "direct") == enum.dig("checks", "string_key") &&
           call.dig("calls", "string_key", "if_captured_truthy", "ok")
      abort "unexpected enum call composition"
    end
    observed_path = File.join(dir, "observations.json")
    evidence = JSON.parse(run(root, "test/observations/Gemfile", "script/observe_reader.rb",
                              "Order#status", target, *inputs, observed_path, code: 1))
    abort "different read domains" unless evidence.fetch("static") == checks.first
    abort "observation digest mismatch" unless evidence.fetch("observations_sha256") == Digest::SHA256.file(observed_path).hexdigest
    expected_rows = observations.fetch("observations").map do |row|
      failed = row.fetch("value").nil? ? %w[facts generated parameter] : []
      row.merge("ok" => failed.empty?, "failed" => failed)
    end
    unless evidence.fetch("status") == "observed_rejection" && evidence.fetch("observations") == expected_rows
      abort "unexpected read evidence"
    end

    expected_blockers = %w[new_nil changed persisted_outside_enum]
    unless evidence.fetch("evidence") == { "possible" => false, "facts_to_parameter" => { "included" => true },
                                           "rejected_observation_ids" => expected_blockers }
      abort "expected nil to block any contract covering these observations"
    end

    guarded = { "possible" => true, "facts_to_parameter" => { "included" => true },
                "rejected_observation_ids" => [], "skipped_observation_ids" => expected_blockers }
    abort "unexpected captured guard verdict" unless evidence.fetch("if_captured_truthy") == guarded

    # Execute only the trusted shop method, in separate processes for the
    # two versions. Recording the exception matters as much as the value.
    probe = <<~'CODE'
      require "json"
      require ARGV.fetch(0)
      inputs = JSON.parse(File.read(ARGV.fetch(1))).fetch("observations")
      guarded = inputs.map do |row|
        value = row.fetch("value")
        value ? ProductCode.new.describe(value) : :skipped
      end
      abort "unexpected conditional calls" unless guarded == ["paid", :skipped, :skipped, :skipped]
      puts JSON.generate(inputs.map do |row|
        ProductCode.new.describe(row.fetch("value"))
      rescue NoMethodError => e
        raise unless e.receiver.nil? && e.name == :split
        { error: e.class.name, method: e.name }
      end)
    CODE
    outputs = files.values_at(0, 2).map do |ruby|
      JSON.parse(run(tydy, "Gemfile", "-e", probe, ruby, observed_path))
    end
    expected = ["paid"] + [{ "error" => "NoMethodError", "method" => "split" }] * 3
    abort "unexpected observed behavior" unless outputs == [expected, expected]
    result[:live] = evidence.except("static", "evidence", "if_captured_truthy").merge("before" => outputs.first, "after" => outputs.last)
  end
  puts JSON.pretty_generate(result)
end
