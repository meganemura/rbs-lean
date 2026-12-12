# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require "digest"

def run(reader, input, code, changes = {})
  executable = File.expand_path("../../script/observe_reader.rb", __dir__)
  files = %w[facts.json order.rbs consumer.rbs].map { File.join(__dir__, _1) }
  Dir.mktmpdir do |tmp|
    changes.each do |index, (from, to)|
      text = File.read(files.fetch(index))
      abort "missing fixture text" unless text.include?(from)
      files[index] = File.join(tmp, "changed-#{index}.rbs")
      File.write(files[index], text.sub(from, to))
    end
    file = File.join(tmp, "observations.json")
    File.binwrite(file, input)
    out, err, status = Open3.capture3(Gem.ruby, executable, reader, "ProductCode#describe", *files, file)
    abort "#{err} #{out}" unless status.exitstatus == code
    result = JSON.parse(out)
    expected = %w[observed_acceptance observed_rejection unsupported].fetch(code)
    abort out unless result.fetch("status") == expected
    if code == 2
      abort out unless result.keys.sort == %w[reason status]
    else
      abort out unless result.fetch("scope") == "provided_observations_only" &&
                       result.fetch("observations_sha256") == Digest::SHA256.hexdigest(input) &&
                       result.fetch("static").fetch("reader") == reader
    end
    result
  end
end

def evidence(row, possible, saved, ids)
  expected = { "possible" => possible, "facts_to_parameter" => saved, "rejected_observation_ids" => ids }
  abort row.inspect unless row.fetch("evidence") == expected
end

def guarded(row, saved, rejected, skipped)
  expected = { "possible" => saved.fetch("included") && rejected.empty?, "facts_to_parameter" => saved,
               "rejected_observation_ids" => rejected, "skipped_observation_ids" => skipped }
  abort row.inspect unless row.fetch("if_captured_truthy") == expected
end

fits = { "included" => true }
rejects_nil = { "included" => false, "counterexample" => nil }
status = "Order#status"
fixture = File.binread(File.join(__dir__, "observations.json"))
observed = run(status, fixture, 1)
abort observed.inspect unless observed.dig("static", "status") == "compatible"
expected = JSON.parse(fixture).fetch("observations").map do |row|
  ok = row.fetch("id") == "reloaded"
  row.merge("ok" => ok, "failed" => ok ? [] : %w[facts generated parameter])
end
abort observed.inspect unless observed.fetch("observations") == expected
evidence(observed, false, fits, %w[new_nil changed persisted_outside_enum])
guarded(observed, fits, [], %w[new_nil changed persisted_outside_enum])

def batch(reader, *values)
  JSON.generate(reader:, observations: values.map.with_index { |value, i| { id: "v-#{i}", value: } })
end

# A good sample cannot override the static failure for the entire domain.
note = "Order#note"
good = run(note, batch(note, "hello"), 0)
evidence(good, false, rejects_nil, [])
abort good.inspect unless good.dig("static", "status") == "incompatible" &&
                          good.fetch("observations") == [{ "id" => "v-0", "value" => "hello", "ok" => true, "failed" => [] }]
[
  [note, nil, %w[parameter]],
  ["Order#coupon_id", 42, %w[parameter]],
  [status, "other", %w[facts generated]]
].each do |reader, value, failures|
  result = run(reader, batch(reader, value), 1)
  row = result.fetch("observations").fetch(0)
  abort result.inspect unless row == { "id" => "v-0", "value" => value, "ok" => false, "failed" => failures }
end

# A nullable parameter admits the lower bound even though the enum
# declarations still reject nil. Likewise for a previously unseen string.
evidence(run(status, fixture, 1, 2 => ["(String)", "(String?)"]), true, fits, [])
evidence(run(status, batch(status, "other", "other"), 1), true, fits, [])
evidence(run(note, batch(note, nil), 1), false, rejects_nil, ["v-0"])

# Generated RBS alone cannot create or remove a saved-domain blocker.
narrow = run(note, batch(note, "hello"), 0, 1 => ["::String?", "::String"])
broad = run(status, batch(status, "paid"), 0, 1 => ['"shipped")', '"shipped")?'])
[narrow, broad].each { |row| abort row.inspect unless row.dig("static", "status") == "reader_mismatch" }
evidence(narrow, false, rejects_nil, [])
evidence(broad, true, fits, [])

# nil is skipped. Both zero and an empty string are passed through.
guarded(run(note, batch(note, nil, "", 0), 1), fits, ["v-2"], ["v-0"])
guarded(run(note, batch(note, nil), 1), fits, [], ["v-0"])
guarded(run("Order#coupon_id", batch("Order#coupon_id", nil), 1),
        { "included" => false, "counterexample" => 0 }, [], ["v-0"])
guarded(run("Order#coupon_id", batch("Order#coupon_id", "", 0), 1, 2 => ["(String)", "(Integer)"]),
        fits, ["v-0"], [])

bad = [
  "null", batch(note, "wrong reader"), batch(status), fixture.sub("new_nil", "changed"),
  fixture.sub("new_nil", ""), fixture.sub('"value": null', '"other": null'),
  fixture.sub('"value": null', '"value": null, "v\u0061lue": "paid"'),
  fixture.sub('"observations":', '"extra": 0, "observations":'),
  *[true, false, 3.5, {}, []].map { batch(status, "paid", _1) }
]
bad.each { run(status, _1, 2) }
puts "Reader observations: 14 batches, #{bad.size} unsupported inputs."
