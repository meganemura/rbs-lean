# frozen_string_literal: true

require_relative "../../script/reader_swap"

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
  abort "installed file changed" unless original == SingleEntry::SIGNATURE.read
end
puts "Reader swap: 11 snapshots and 132 inherited signatures checked. All six missed subclasses changed exactly two readers."
puts "The equal-argument control produced identical bytes. Only the recorded swap preserves all possible arguments."
