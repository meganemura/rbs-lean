# frozen_string_literal: true

# Keep the original whole-file enumeration as an independent regression
# oracle. The production verifier checks one site at a time.
require_relative "../../script/verify_reader_swap"

original = SingleEntry::SIGNATURE.read
[original, ReaderSwap.equal_control(original)].each_with_index do |before, control|
  slots = ReaderSwap.layout(before)
  names = slots.keys.compact
  by_file = Hash.new { |h, k| h[k] = [] }
  VerifyReaderSwap::ORDERS.repeated_permutation(names.size) do |orders|
    moves = names.zip(orders).to_h
    edits = slots.flat_map do |receiver, pair|
      order = receiver ? moves.fetch(receiver) : [1, 0]
      pair.zip(pair.values_at(*order).map(&:source))
    end
    by_file[ReaderSwap.replace(before, edits)] << orders
  end
  abort "unexpected collisions" unless by_file.size == (control.zero? ? 64 : 32)
  ordered_names, input = VerifyReaderSwap.layout(before)
  abort "source order mismatch" unless names == ordered_names
  queries = by_file.keys.map.with_index { |after, i| input.merge(id: i.to_s, after:) }
  oracle(queries, "--swap-sites").zip(by_file.values).each do |row, expected|
    head, first, *remaining = row.fetch("choices")
    actual = first.product(*remaining).map { |flags| flags.map { _1 ? [1, 0] : [0, 1] } }
    abort row.inspect unless row.fetch("ok") && head == [true] && actual == expected
  end
  # Deliberate edits around the slots, in a slot and after the final site.
  after = by_file.keys.first
  broken = [after.sub("module RBS", "module XYZ"), after.sub("[D, N]", "[D,N]"),
            after.sub("GlobalEntry", "OtherEntry"), after.sub("ConstantEntry", "ConstantENTRY"),
            after.sub("TypeName", "TypeNamX"), after.sub("Symbol", "Object"),
            after.sub("\n", "\r\n"), after + " ", after.chop]
  abort "unchanged mutation" if broken.include?(after)
  cases = broken.map.with_index { |value, i| input.merge(id: "bad#{i}", after: value) }
  cases << input.merge(id: "missing", sites: input[:sites].take(6), after:)
  cases << input.merge(id: "stale", before: before + " ", after:)
  oracle(cases, "--swap-sites").each do |row|
    abort row.inspect unless row["failed"] == ["source"] && !row["ok"]
  end
end
puts "Site scan matched 128 histories across 96 distinct RBS files and rejected 22 out-of-scope changes."

# RBS locations count characters. Check the actual pinned declaration
# with one-, two-, three- and four-byte characters before both slots.
unicode = "# Café 茶 🍀\n" + original
left, right = ReaderSwap.layout(unicode).fetch("::RBS::Environment::GlobalEntry")
prefix = unicode[0...left.start_pos]
separator = unicode[left.end_pos...right.start_pos]
tail = unicode[right.end_pos..]
abort unless [prefix.bytesize - prefix.length, unicode[left.start_pos...left.end_pos]] == [6, "Symbol"]
abort if unicode.byteslice(left.start_pos...left.end_pos) == left.source
after = ReaderSwap.replace(unicode, [[left, right.source], [right, left.source]])
expected = unicode.sub("class GlobalEntry < SingleEntry[Symbol, AST::Declarations::Global]",
                       "class GlobalEntry < SingleEntry[AST::Declarations::Global, Symbol]")
abort unless after == expected && after.bytesize == unicode.bytesize
abort unless after.byteslice(0...prefix.bytesize) == prefix &&
             after.byteslice((prefix.bytesize + right.source.bytesize)...(after.bytesize - tail.bytesize)) ==
               separator + left.source &&
             after.byteslice((after.bytesize - tail.bytesize)..) == tail
request = { id: "unicode-source", before: unicode, sites: [[prefix, left.source, separator, right.source]],
            tail:, after: }
row = oracle([request], "--swap-sites").first
abort row.inspect unless row.fetch("ok") && row.fetch("choices") == [[true]]
puts "Swapped two real RBS slots after a UTF-8 prefix without changing the surrounding bytes."
