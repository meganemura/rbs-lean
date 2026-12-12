# frozen_string_literal: true

require_relative "../../script/indexed_assignment"

before = <<~RUBY
  class Slot
    def update(make_receiver, make_index, make_value)
      make_receiver.call[make_index.call] ||= make_value.call
    end
  end
RUBY
after = before.sub("make_receiver.call[make_index.call] ||= make_value.call", <<~'RUBY'.strip)
  target = make_receiver.call
    slot = make_index.call
    target[slot] || (target[slot] = make_value.call)
RUBY

selector = "Slot#update"
mutants = [
  after.sub("slot = make_index.call", "target = make_index.call"),
  after.gsub(/\btarget\b/, "make_receiver"),
  after.sub("target = make_receiver.call\n  slot = make_index.call",
            "slot = make_index.call\n  target = make_receiver.call"),
  after.sub("target[slot] =", "target[make_index.call] ="),
  after.sub("target[slot] ||", "target[slot] &&"),
  after.sub(" = make_value.call", " = make_index.call"),
  after.sub("class Slot", "class Slot\n  def extra; end")
]
mutants.each do |code|
  abort "mutation did not change input" if code == after
  IndexedAssignment.render(before, code, selector)
  abort "unexpected recognition of #{code}"
rescue ArgumentError
  next
end

Dir.mktmpdir("indexed-proof") do |dir|
  paths = %w[before.rb after.rb proof.lean].map { File.join(dir, _1) }
  left, right, evidence = paths
  File.write(left, before)
  File.write(right, after)
  cli = [Gem.ruby, File.expand_path("../../script/indexed_assignment.rb", __dir__)]
  issued, status = Open3.capture2e(*cli, "issue", selector, left, right)
  abort issued unless status.success?
  File.binwrite(evidence, issued)
  verified, status = Open3.capture2e(*cli, "verify", selector, *paths)
  abort verified unless status.success? && JSON.parse(verified).fetch("scope") == "indexed_assignment"

  File.write(right, after.sub("target[slot] ||", "target[slot]  ||"))
  rejected, status = Open3.capture2e(*cli, "verify", selector, *paths)
  abort rejected unless status.exitstatus == 1 && JSON.parse(rejected).fetch("status") == "mismatch"

  File.write(right, after)
  File.binwrite(evidence, issued + "\n")
  rejected, status = Open3.capture2e(*cli, "verify", selector, *paths)
  abort rejected unless status.exitstatus == 1 && JSON.parse(rejected).fetch("status") == "mismatch"
end

classes = [before, after].map do |ruby|
  Module.new.module_eval(ruby + "\nSlot", __FILE__)
end
observed = classes.map do |klass|
  log = []
  array = [nil]
  operand = ->(event, value) { -> { log << event; value } }
  arguments = [operand.call(:receiver, array), operand.call(:index, 0), operand.call(:rhs, 7)]
  [klass.new.update(*arguments), array, log]
end
abort observed.inspect unless observed == [[7, [7], %i[receiver index rhs]]] * 2
puts "Rechecked the two Ruby snapshots with Lean and rejected seven edits, stale input and altered proof bytes."
