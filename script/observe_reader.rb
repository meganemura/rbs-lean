# frozen_string_literal: true

require_relative "reader"

module ObservedReader
  module_function

  # Every entry must contain an explicit value. A missing key is not nil.
  def decode(reader, bytes)
    raise ArgumentError, "expected UTF-8" unless bytes.valid_encoding?
    data = JSON.parse(bytes, object_class: Reader::UniqueKeys)
    unless data.is_a?(Hash) && data.size == 2 && data["reader"] == reader &&
           data["observations"].is_a?(Array) && !data["observations"].empty?
      raise ArgumentError, "expected #{reader} and a nonempty observation list"
    end
    seen = {}
    data.fetch("observations").map do |entry|
      unless entry.is_a?(Hash) && entry.size == 2 && entry["id"].is_a?(String) && !entry["id"].empty?
        raise ArgumentError, "expected an observation id and a value"
      end
      id = entry.fetch("id")
      raise ArgumentError, "duplicate observation id #{id}" if seen.key?(id)
      seen[id] = true
      value = entry.fetch("value")
      unless value.nil? || value.is_a?(String) || value.is_a?(Integer)
        raise ArgumentError, "expected a string, integer or nil for #{id}"
      end
      { id:, value: }
    end
  end

  # Reader.possible_iff looks directly at the saved domain and observed
  # values. Generated RBS can differ from both and is reported separately.
  def evidence(saved, observations)
    rejected = observations.filter_map { |row| row[:id] if row[:failed].include?("parameter") }
    { possible: saved.fetch(:included) && rejected.empty?, facts_to_parameter: saved,
      rejected_observation_ids: rejected }
  end

  def check(reader, target, files, bytes)
    entries = decode(reader, bytes)
    static, domains = Reader.prepare(reader, target, files)
    rows = oracle(entries.map { |entry| domains.merge(entry) }, "--observe")
    observations = entries.zip(rows).map do |entry, row|
      entry.merge(ok: row.fetch("ok"), failed: row.fetch("failed"))
    end
    # In this fragment nil alone is falsey. This scenario uses the
    # same captured value for the condition and the call argument.
    forwarded, skipped = observations.partition { _1.fetch(:value) }
    saved = Reader.inclusions(
      unguarded: domains.values_at(:facts, :parameter),
      guarded: [domains.fetch(:facts).merge(nullable: false), domains.fetch(:parameter)]
    )
    guarded = evidence(saved.fetch(:guarded), forwarded)
    guarded[:skipped_observation_ids] = skipped.map { _1.fetch(:id) }
    status = observations.all? { _1[:ok] } ? "observed_acceptance" : "observed_rejection"
    { status:, scope: "provided_observations_only", static:, observations_sha256: Digest::SHA256.hexdigest(bytes),
      observations:, evidence: evidence(saved.fetch(:unguarded), observations),
      if_captured_truthy: guarded }
  end
end

if $PROGRAM_NAME == __FILE__
  unless ARGV.size == 6
    abort "Usage: ruby script/observe_reader.rb Model#reader Class#method facts.json generated.rbs consumer.rbs observations.json"
  end
  reader, target, *paths, observations = ARGV
  begin
    result = ObservedReader.check(reader, target, Reader.read_files(paths), File.binread(observations).force_encoding("UTF-8"))
    puts JSON.generate(result)
    exit(result[:status] == "observed_acceptance" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
