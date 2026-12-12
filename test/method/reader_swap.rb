# frozen_string_literal: true

require_relative "../../script/verify_reader_swap"

def verify_cli(code, *args)
  cli = File.expand_path("../../script/verify_reader_swap.rb", __dir__)
  out, err, status = Open3.capture3(Gem.ruby, cli, *args.map(&:to_s))
  abort [args, status, out, err].inspect unless status.exitstatus == code
  if args.first == "issue" && code.zero?
    abort err unless err.empty?
    return out
  end
  json = code == 2 || args.first == "issue" ? err : out
  abort "failed issue generated output" if args.first == "issue" && !out.empty?
  JSON.parse(json)
end

Dir.mktmpdir do |tmp|
  out = Pathname(tmp) + "snapshots"
  report = ReaderSwap.run(output: out)
  abort report.inspect unless report[:version] == "4.2.0"
  files = report[:sha256]
  comparisons = report[:comparisons]
  abort report.inspect unless files.size == 11 && comparisons.size == 9
  files.each do |label, hash|
    path = out + "#{label}.rbs"
    abort path.to_s unless path.file? && Digest::SHA256.file(path).hexdigest == hash
  end
  original = (out + "original.rbs").read
  coordinated = (out + "original_coordinated.rbs").read
  abort unless original == SingleEntry::SIGNATURE.read
  abort unless coordinated.include?("class SingleEntry[D, N]") && ReaderSwap.edit(coordinated).first == original
  names = %w[ModuleAliasEntry ClassAliasEntry InterfaceEntry TypeAliasEntry ConstantEntry GlobalEntry]
  receivers = names.map { "#{SingleEntry::PREFIX}#{_1}" }
  names.each do |klass|
    receiver = "#{SingleEntry::PREFIX}#{klass}"
    key = "original_missed_#{klass}"
    after = (out + "#{key}.rbs").read
    # Every incomplete copy differs from the fully updated signature
    # only on the chosen subclass declaration.
    line = original.lines.find { _1.include?("class #{klass} < SingleEntry[") }
    edited = coordinated.lines.find { _1.include?("class #{klass} < SingleEntry[") }
    abort key unless line != edited && coordinated.sub(edited, line) == after
    row = comparisons.fetch(key)
    abort row.inspect unless row[:not_universal] == [receiver] &&
      row[:changed].map { _1[:reader] } == %w[name decl].map { "#{receiver}##{_1}" } &&
      row[:changed].map { _1[:before] } == row[:changed].map { _1[:after] }.reverse
    abort row.inspect unless row[:origins].keys.sort == receivers.sort &&
      row[:origins].all? { |label, order| order == (label == receiver ? [0, 1] : [1, 0]) }
  end
  %w[original_coordinated equal_control_coordinated].each do |key|
    row = comparisons.fetch(key)
    abort row.inspect unless row[:changed].empty? && row[:not_universal].empty? &&
      row[:origins].values.uniq == [[1, 0]]
  end
  # No observer of the resulting bytes can recover this provenance.
  global = "#{SingleEntry::PREFIX}GlobalEntry"
  key = "equal_control_missed_GlobalEntry"
  row = comparisons.fetch(key)
  abort row.inspect unless row[:changed].empty? && row[:not_universal] == [global] && row[:origins][global] == [0, 1]
  abort "different bytes" unless (out + "#{key}.rbs").binread == (out + "equal_control_coordinated.rbs").binread
  begin
    ReaderSwap.edit(original, omit: "missing")
    abort "unknown child accepted"
  rescue ArgumentError
    nil
  end
  before = out + "original.rbs"
  after = out + "original_coordinated.rbs"
  order = out + "original_coordinated.json"
  missed = out + "original_missed_GlobalEntry.rbs"
  conflict = out + "original_missed_GlobalEntry.json"
  proof = out + "operation.lean"
  issued = verify_cli(0, "issue", before, after, order)
  abort "committed proof changed" unless issued.b == File.binread(File.expand_path("../SingleEntryProof.lean", __dir__))
  proof.binwrite(issued)
  op = verify_cli(0, "verify", before, after, proof, order)
  abort op.inspect unless op["status"] == "verified" && op["scope"] == "operation" &&
    op["ambiguous"].empty? && op["not_universal"].empty?
  abort unless verify_cli(1, "verify", before, after, proof)["status"] == "mismatch"
  abort unless verify_cli(2, "check", before, after, conflict)["status"] == "unsupported"
  failed = verify_cli(1, "check", before, missed)
  abort failed.inspect unless failed["changed"].map { _1["reader"] } == ["#{global}#name", "#{global}#decl"]
  abort unless verify_cli(1, "issue", before, missed)["status"] == "changed"
  changed = out + "unexpected.rbs"
  changed.write(after.read + "# outside the edit\n")
  abort unless verify_cli(2, "check", before, changed)["status"] == "unsupported"
  abort unless verify_cli(2, "check", changed, after)["status"] == "unsupported"

  equal = out + "equal_control.rbs"
  same = out + "equal_control_coordinated.rbs"
  omit = out + "equal_control_missed_GlobalEntry.json"
  concrete = verify_cli(0, "check", equal, same)
  abort concrete.inspect unless concrete["ambiguous"] == [global] && concrete["scope"] == "concrete" &&
    concrete["possible"][global] == [[0, 1], [1, 0]] && !concrete.key?("not_universal")
  control = verify_cli(1, "issue", equal, same, omit)
  abort control.inspect unless control["status"] == "not_universal" &&
    control["not_universal"] == [global] && control["changed"].empty?
  abort unless verify_cli(1, "verify", equal, same, proof, order)["status"] == "mismatch"
  concrete_proof = verify_cli(0, "issue", equal, same)
  abort if concrete_proof.include?("theorem operation")
  proof.binwrite(concrete_proof)
  verified = verify_cli(0, "verify", equal, out + "equal_control_missed_GlobalEntry.rbs", proof)
  abort verified.inspect unless verified["scope"] == "concrete" && verified["ambiguous"] == [global]
  proof.binwrite(concrete_proof + "-- changed\n")
  abort unless verify_cli(1, "verify", equal, same, proof)["status"] == "mismatch"
  abort "installed file changed" unless original == SingleEntry::SIGNATURE.read
end
puts "Reader swap: 11 snapshots and 132 inherited signatures checked. All six missed subclasses changed exactly two readers."
puts "The equal-argument control produced identical bytes. Only the recorded swap preserves all possible arguments."
puts "Replayed concrete and recorded Lean proofs, a hidden omission and stale or contradictory evidence."
