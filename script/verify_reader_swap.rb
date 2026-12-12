# frozen_string_literal: true

# Compare actual file bytes under the fixed two-slot edit. Never run
# user-supplied Lean. Only replay code regenerated from these projections.
require_relative "reader_swap"

module VerifyReaderSwap
  module_function

  ORIGINAL = "1c342d9ac7c63658365b75a2f2dbd938053019d9a0a9479d53cb3c4224bb6cbe"
  ORDERS = [[0, 1], [1, 0]].freeze

  def hash_bytes(text)
    Digest::SHA256.hexdigest(text)
  end

  # The parser supplies the spans in the accepted original only. Lean
  # reconstructs it, then checks each complete span and both surroundings.
  def layout(before)
    original = SingleEntry::SIGNATURE.read
    raise ArgumentError, "expected pinned RBS 4.2.0" unless RBS::VERSION == "4.2.0" && hash_bytes(original) == ORIGINAL
    unless [original, ReaderSwap.equal_control(original)].include?(before)
      raise ArgumentError, "expected the pinned original or the equal-argument control"
    end
    slots = ReaderSwap.layout(before).sort_by { |_, (left, _)| left.start_pos }
    names = slots.map(&:first)
    raise ArgumentError, "expected formals then six children" unless names.size == 7 && names.shift.nil?
    start = 0
    sites = slots.map do |_, (left, right)|
      unless start <= left.start_pos && left.end_pos < right.start_pos && right.end_pos <= before.length
        raise ArgumentError, "unordered source spans"
      end
      site = [before[start...left.start_pos], left.source, before[left.end_pos...right.start_pos], right.source]
      start = right.end_pos
      site
    end
    [names, { before:, sites:, tail: before[start..] }]
  end

  def choices(before, after)
    raise ArgumentError, "expected UTF-8 files" unless before.valid_encoding? && after.valid_encoding?
    names, input = layout(before)
    row = oracle([input.merge(id: "sites", after:)], "--swap-sites").first
    raise ArgumentError, "unexpected changes outside the accepted reorder" unless row.fetch("ok")
    formal, *groups = row.fetch("choices")
    raise ArgumentError, "incomplete site check" unless formal == [true] && groups.size == names.size
    names.zip(groups).to_h.transform_values { |flags| flags.map { _1 ? ORDERS.last : ORDERS.first } }
  end

  def check(before, after, record)
    candidates = choices(before, after)
    orders = JSON.parse(record, object_class: Reader::UniqueKeys) if record
    if record
      unless orders.is_a?(Hash) && orders.keys.sort == candidates.keys.sort &&
             candidates.all? { |name, options| options.any? { _1.eql?(orders.fetch(name)) } }
        raise ArgumentError, "order record contradicts the files"
      end
    end
    sources = Dir.mktmpdir do |tmp|
      dir = Pathname(tmp) + "sig"
      FileUtils.cp_r(SingleEntry::ROOT + "sig", dir)
      [before, after].map { ReaderSwap.snapshot(dir, _1) }
    end
    queries, changes = ReaderSwap.project(*sources, candidates.keys)
    possible = oracle(queries, "--reader-swap").to_h do |row|
      name = row.fetch("id")
      compatible = row.fetch("possible")
      unless compatible.sort == candidates.fetch(name).sort && row.fetch("ok") == changes.fetch(name).empty?
        raise ArgumentError, "byte, lookup and substitution checks disagree"
      end
      [name, compatible]
    end
    hashes = { before: hash_bytes(before), after: hash_bytes(after) }
    scope = record ? "operation" : "concrete"
    report = { scope:, sha256: hashes, changed: changes.values.flatten, possible:,
               ambiguous: possible.select { |_, options| options.length > 1 }.keys }
    if orders
      hashes[:record] = hash_bytes(record)
      rows = oracle(queries.map { _1.merge(origins: orders.fetch(_1[:id])) }, "--reader-swap")
      report[:not_universal] = rows.reject { _1.fetch("universal") }.map { _1.fetch("id") }
    end
    report[:status] = if !report[:changed].empty?
                        "changed"
                      elsif record && !report[:not_universal].empty?
                        "not_universal"
                      else
                        "preserved"
                      end
    [report, queries, orders]
  end

  def pair(args)
    unless args.size == 2 && args.all? { /\A[A-Za-z0-9_:| ]+\z/.match?(_1) }
      raise ArgumentError, "unexpected resolved type"
    end
    "(#{args.map(&:dump).join(', ')})"
  end

  def render(report, queries, orders)
    raise ArgumentError, "failed comparison" unless report[:status] == "preserved"
    code = ["import Rbs.ReaderSwap", "", "namespace SingleEntryProof", "open Rbs.ReaderSwap", ""]
    report[:sha256].each { |key, hash| code << "-- #{key} SHA-256 #{hash}" }
    queries.each do |q|
      receiver = q[:id]
      label = receiver.delete_prefix(SingleEntry::PREFIX)
      raise ArgumentError, "unexpected declaration" unless /\A[A-Z]\w*\z/.match?(label) && q[:owner] == SingleEntry::OWNER
      options = report[:possible].fetch(receiver).map { _1 == [1, 0] }
      code << "" << "namespace #{label}"
      code << "def original := #{pair(q.fetch(:before))}"
      code << "def edited := #{pair(q.fetch(:after))}"
      code << "theorem compatible : possible original edited = [#{options.join(', ')}] := by decide +kernel"
      code << 'theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :='
      code << '  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)'
      if orders
        code << "def moved := #{orders.fetch(receiver) == [1, 0]}"
        code << "theorem recorded : applyEdit moved original = edited := by decide +kernel"
        code << "theorem operation (T : Type) (args : T × T) :"
        code << '    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :='
        code << '  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args'
      end
      code << "end #{label}"
    end
    (code + ["", "end SingleEntryProof", ""]).join("\n")
  end

  def replay(generated)
    Dir.mktmpdir do |dir|
      path = File.join(dir, "SingleEntryProof.lean")
      File.binwrite(path, generated)
      out, status = Open3.capture2e("lake", "env", "lean", "-DwarningAsError=true", path,
                                   chdir: File.expand_path("..", __dir__))
      raise ArgumentError, "Lean rejected generated proof: #{out}" unless status.success?
    end
  end

  def cli(args)
    mode, before, after, *paths = args
    proof = paths.shift if mode == "verify"
    unless %w[check issue verify].include?(mode) && before && after && paths.size <= 1 && (mode != "verify" || proof)
      raise ArgumentError, "usage: check|issue BEFORE AFTER [ORDERS.json] or verify BEFORE AFTER PROOF.lean [ORDERS.json]"
    end
    inputs = [before, after].map { File.binread(_1).force_encoding("UTF-8") }
    report, queries, orders = check(*inputs, paths.first && File.binread(paths.first))
    unless report[:status] == "preserved"
      (mode == "issue" ? $stderr : $stdout).puts JSON.generate(report)
      return 1
    end
    if mode == "check"
      puts JSON.generate(report)
      return 0
    end
    generated = render(report, queries, orders)
    if proof && File.binread(proof) != generated.b
      puts JSON.generate(status: "mismatch", reason: "proof differs from regeneration")
      return 1
    end
    replay(generated)
    if proof
      puts JSON.generate(report.merge(status: "verified", proof_sha256: hash_bytes(generated)))
    else
      $stdout.write(generated)
    end
    0
  rescue SystemCallError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    warn JSON.generate(status: "unsupported", reason: e.message)
    2
  end
end

exit VerifyReaderSwap.cli(ARGV) if $PROGRAM_NAME == __FILE__
