# frozen_string_literal: true

require_relative "../../script/type_argument_edit"

data = TypeArgumentEdit.report
original = data.fetch(:baseline)
expected = [[[""], ["🍵", "rbs", ""], ["tea"]], ["RuntimeError", nil]]
data.each do |name, row|
  raise [name, row].inspect unless row[:runtime] == expected && row[:tools] == { steep: [], scarp: [] }
  expanded = name == :closing ? [] : [["::String"]]
  raise [name, row[:sites]].inspect unless row[:sites].map { _1.fetch(:expanded) } == expanded
end
shifted = data.fetch(:shifted)
match = shifted[:target]
decoys = shifted[:selectors].select { _1[:method] == :map && _1 != match }
raise "expected an extra map before the original" unless decoys.size == 1 && decoys.first[:first] < match[:first] &&
  match[:first] - original[:target][:first] == shifted[:chunks][:inserted].bytesize &&
  shifted[:chunks][:inserted].length < shifted[:chunks][:inserted].bytesize
raise "missing overwritten selector" unless data.fetch(:overwritten)[:target][:method] == :collect

Dir.mktmpdir do |dir|
  file = File.join(dir, "TypeArgumentEditProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", file]
  File.write(file, TypeArgumentEdit.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  shifted[:target] = decoys.first
  File.write(file, TypeArgumentEdit.lean(data))
  out, err, status = Open3.capture3(*command)
  raise "expected the same-name decoy to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("transport edit_shifted")
end

puts "Type argument edits: transported the installed Buffer#lines selector through three edits."
puts "Lean distinguished preserved and detached arguments, rejected the same-name decoy and declined the overwritten selector."
