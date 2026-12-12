# frozen_string_literal: true

require_relative "../../script/sorter_visibility"

rows = SorterVisibility.report
abort "stale visibility replay" unless File.read(File.expand_path("../SorterVisibility.lean", __dir__)) ==
                                       SorterVisibility.proof(rows)
abort "incomplete visibility matrix" unless rows.size == 34
changes = Hash.new(0)
rows.each do |row|
  expected = if row[:kind] == :method
               :"#{row[:original]}_instance_methods"
             elsif row[:singleton]
               :singleton_attributes
             else
               :instance_attributes
             end
  abort "unexpected bucket" unless row[:bucket] == expected
  changes[[row[:original], row[:final]]] += row[:signatures].size
end
abort changes.inspect unless changes == { %i[private public] => 24, %i[public private] => 4,
                                         %i[private private] => 4, %i[public public] => 48 }
disagreements = rows.select { _1[:original] != _1[:annotated] }
abort "unexpected early disagreement" unless disagreements.size == 3 &&
  disagreements.all? { _1[:singleton] && _1[:style] == :marker }
puts "Sorter visibility: 34 declarations, 24 methods became public and 4 became private. All signatures stayed fixed."
puts "Three singleton marker annotations differed from DefinitionBuilder. CRuby retained every original access decision."
