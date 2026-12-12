# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require "digest"

def run(reader, input, code)
  executable = File.expand_path("../../script/observe_reader.rb", __dir__)
  files = %w[facts.json order.rbs consumer.rbs].map { File.join(__dir__, _1) }
  Dir.mktmpdir do |tmp|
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

status = "Order#status"
fixture = File.binread(File.join(__dir__, "observations.json"))
observed = run(status, fixture, 1)
abort observed.inspect unless observed.dig("static", "status") == "compatible"
expected = JSON.parse(fixture).fetch("observations").map do |row|
  ok = row.fetch("id") == "reloaded"
  row.merge("ok" => ok, "failed" => ok ? [] : %w[facts generated parameter])
end
abort observed.inspect unless observed.fetch("observations") == expected

def batch(reader, *values)
  JSON.generate(reader:, observations: values.map.with_index { |value, i| { id: "v-#{i}", value: } })
end

# A good sample cannot override the static failure for the entire domain.
note = "Order#note"
good = run(note, batch(note, "hello"), 0)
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

bad = [
  "null", batch(note, "wrong reader"), batch(status), fixture.sub("new_nil", "changed"),
  fixture.sub("new_nil", ""), fixture.sub('"value": null', '"other": null'),
  fixture.sub('"value": null', '"value": null, "v\u0061lue": "paid"'),
  fixture.sub('"observations":', '"extra": 0, "observations":'),
  *[true, false, 3.5, {}, []].map { batch(status, "paid", _1) }
]
bad.each { run(status, _1, 2) }
puts "Reader observations: 5 batches, #{bad.size} unsupported inputs."
