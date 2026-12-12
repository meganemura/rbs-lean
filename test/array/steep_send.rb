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

# The Parser builder only inserts :[] as a selector when emit_index
# is disabled. With the other setting op_assign instead gets :indexasgn.
abort if Steep::Source::Builder.emit_index
alternate = Class.new(Steep::Source::Builder)
alternate.emit_index = true
buffer = Parser::Source::Buffer.new("index.rb", 1, source: "o[0] ||= 1")
lhs, = Prism::Translation::Parser34.new(alternate.new).parse(buffer).children
abort lhs.inspect unless lhs.type == :indexasgn && lhs.children.fetch(1).type == :int

# Parser::AST::Node.new alone does not establish the send layout.
short = Parser::AST::Node.new(:send, [nil])
bad = oracle([{ id: "synthetic", access: "overwrite", length: short.children.length, index: 1 }], "--array").first
abort bad.inspect unless bad.fetch("failed") == ["extends"]
puts "Checked four Steep send layouts, two other AST node kinds, and one short synthetic send."
