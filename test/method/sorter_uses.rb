# frozen_string_literal: true

require_relative "../../script/sorter_uses"

def reject_input(message)
  yield
  raise "accepted #{message}"
rescue ArgumentError => e
  raise unless e.message == message
end

reject_input("out-of-scope edit") do
  SorterUses.candidate(SorterUses.fixed.sub("directives + sigs", "directives + sigs.reverse"))
end
reject_input("expected an explicit use clause") do
  SorterUses.imports(RBS::Parser.parse_signature("use Lib::*\n")[1])
end
reject_input("duplicate local name") do
  SorterUses.imports(RBS::Parser.parse_signature("use Lib::Thing\nuse Other::Thing\n")[1])
end

edited = SorterUses.candidate(SorterUses.fixed)
examples = SorterUses.examples(edited)
global = { type: "() -> ::Thing" }
lib = { type: "() -> ::Lib::Thing" }
expected = { missing: { missing: "Thing" }, shadow: global,
             renamed: { type: "() -> ::Item" }, same: global, unbound: global }
raise unless examples.transform_values { _1[:original] } == expected
examples.each do |key, result|
  input = [:same, :unbound].include?(key) ? global : lib
  raise key.to_s unless result[:input] == input && result[:fixed] == input
end

corpus = SorterUses.corpus(edited)
raise unless corpus[:files] == 92 && corpus[:failed] == %w[ast/ruby/annotations.rbs ast/ruby/members.rbs]
comment, blocks, parse = SorterUses::REFERENCES.keys
raise unless corpus[:changed] == {
  comment => [["Comment", "Prism::Comment"]],
  blocks => [["CommentBlock", "RBS::AST::Ruby::CommentBlock"]],
  parse => [["Declarations", "RBS::AST::Ruby::Declarations"]]
}
methods = corpus.fetch(:methods)
raise unless methods[:input] == {
  comment => { type: "(::RBS::Buffer source_buffer, ::Array[::Prism::Comment]) -> void" },
  blocks => { type: "() -> ::Array[::RBS::AST::Ruby::CommentBlock]" },
  parse => { type: "(::Prism::node, ::Prism::Location) -> ::RBS::AST::Ruby::Declarations::ClassDecl::SuperClass?" }
}
raise unless methods[:original] == {
  comment => { type: "(::RBS::Buffer source_buffer, ::Array[::RBS::AST::Comment]) -> void" },
  blocks => { missing: "CommentBlock" },
  parse => { missing: "Declarations::ClassDecl::SuperClass" }
}
raise unless methods[:fixed] == methods[:input]
puts "Sorter#run dropped use in three bundled files, rebinding one name and losing two. Forwarding preserved all three."
