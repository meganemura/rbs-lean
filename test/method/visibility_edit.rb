# frozen_string_literal: true

require_relative "../../script/visibility_edit"

variants = VisibilityEdit.compare
raise "fixture drift" unless variants.values.all? { _1.size == 34 }
counts = variants.transform_values { VisibilityEdit.counts(_1) }
abort counts.inspect unless counts == {
  original: { "public_to_public" => 48, "private_to_public" => 24, "private_to_private" => 4, "public_to_private" => 4 },
  retain: { "public_to_public" => 44, "private_to_private" => 28, "public_to_private" => 8 },
  corrected: { "public_to_public" => 52, "private_to_private" => 28 }
}
variants[:original].zip(variants[:retain], variants[:corrected]).each do |old, retain, fixed|
  regression = old[:singleton] && old[:inline].nil? && old[:markers].last == :private
  abort "unexpected retention failure" unless (retain[:final] != old[:original]) == regression
  abort "new regression" unless fixed[:final] == old[:original]
  abort "no baseline for regression" if regression && old[:final] != old[:original]
end
[false, true].repeated_permutation(3) do |flags|
  proposal = VisibilityEdit.source(flags)
  abort "wrong policy" unless VisibilityEdit.project(proposal)[:flags] == flags
end

def rejected
  yield
  abort "expected rejection"
rescue ArgumentError
  nil
end

text = VisibilityEdit.source(VisibilityEdit::EDITS.fetch(:corrected))
rejected { VisibilityEdit.project(text.sub("members.inject", "members.map")) }
rejected { VisibilityEdit.project(text.sub("? :public :", "? :private :")) }
bytes = File.binread(File.expand_path("../VisibilityEdit.lean", __dir__))
VisibilityEdit.verify(bytes)
rejected { VisibilityEdit.verify(bytes.sub("corrected SHA-256", "other SHA-256")) }
rejected { VisibilityEdit.verify(bytes.sub("true, true, true", "false, true, true")) }
puts "Visibility edits: simple retention regressed 8 methods. Corrected defaults preserved 80 methods and alias links."
puts "Verified the regenerated Lean file. Rejected two unrelated edits and two stale proofs."
