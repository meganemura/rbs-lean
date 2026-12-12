# frozen_string_literal: true

require_relative "../../script/arithmetic_certificate"

prefixes = ["", "%a{a} ", "%a{Café} ", "%a{日本} ", "%a{🍀} ", "%a{é🍀} "]
lean = +"import Rbs.SourcePosition\nopen Rbs.SourcePosition\n"
checked = 0
prefixes.each_with_index do |prefix, i|
  # The preceding line must not affect a column on the declaration line.
  source = "# 🍀 before the declaration\n#{prefix}type Missing::price = Integer\n"
  definition = Reader.only(RBS::Parser.parse_signature(source).last, "type alias")
  location = definition.location[:name]
  line = source.lines.fetch(location.start_line - 1).chomp
  start = location.start_column
  finish = location.end_column
  abort location.source unless line[start...finish] == location.source && location.source == "Missing::price"

  # Decimal scalar values build data for Lean without parsing any part
  # of the input text as Lean syntax.
  chars = line.codepoints.map { |n| "Char.ofNat #{n}" }.join(", ")
  name = "diagnosticLine#{i}"
  lean << "def #{name} : List Char := [#{chars}]\n"
  endpoints = [start, finish]
  {
    scalar: ->(text) { text.length },
    utf8: ->(text) { text.bytesize },
    utf16: ->(text) { text.encode("UTF-16LE").bytesize / 2 }
  }.each do |unit, measure|
    boundaries = (0..line.length).map { |count| measure.call(line[0, count]) }
    endpoints.each do |count|
      lead = line[0, count].codepoints.map { |n| "Char.ofNat #{n}" }.join(", ")
      expected = boundaries.fetch(count)
      lean << "example : column .#{unit} [#{lead}] = #{expected} := rfl\n"
      lean << "example : decode .#{unit} #{name} #{expected} = some #{count} := rfl\n"
      checked += 2
    end
    # Reject a partial encoding and a position past the end of the line.
    interior = (0..boundaries.last).find { !boundaries.include?(_1) }
    [interior, boundaries.last + 1].compact.each do |offset|
      lean << "example : decode .#{unit} #{name} #{offset} = none := rfl\n"
      checked += 1
    end
  end
end

ArithmeticCertificate.replay(lean)
puts "Checked #{checked} column calculations and boundary decisions at real RBS parser spans."
