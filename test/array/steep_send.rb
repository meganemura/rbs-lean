# frozen_string_literal: true

require "steep"

assignments = {
  "o.attr ||= 1" => [:send, 2, :attr],
  "o.attr &&= 1" => [:send, 2, :attr],
  "o[0] ||= 1" => [:send, 3, :[]],
  "o[0, 1] &&= 1" => [:send, 4, :[]],
  "o&.attr ||= 1" => [:csend, 2, :attr]
}

requests = assignments.filter_map do |source, expected|
  buffer = Parser::Source::Buffer.new("example.rb", 1, source: source)
  lhs, = Steep::Source.new_parser.parse(buffer).children
  abort source unless [lhs.type, lhs.children.length, lhs.children.fetch(1)] == expected
  next unless lhs.type == :send

  # Steep duplicates this child array and changes the selector slot.
  children = lhs.children.dup
  children[1] = :"#{children[1]}="
  abort source unless children == lhs.children.map.with_index { |child, i| i == 1 ? :"#{child}=" : child }
  { id: source, access: "overwrite", length: lhs.children.length, index: 1 }
end

results = oracle(requests, "--array")
abort results.inspect unless results.size == 4 && results.all? { _1.fetch("ok") }
puts "Steep's parser supplied a selector slot in four send cases and a distinct safe-navigation node."
