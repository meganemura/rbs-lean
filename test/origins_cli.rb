# frozen_string_literal: true

require_relative "../script/matrix"

# Independent evaluator over object references. Never evaluate request text.
def reference(row)
  args = row.fetch(:parameters).map { Object.new }
  env = row.fetch(:parameters).zip(args).to_h
  row.fetch(:copies).each { |dst, src| env[dst] = env.fetch(src) }
  values = row.fetch(:reads).map { env.fetch(_1) }
  positions = values.map { |v| args.index { _1.equal?(v) } }
  { "id" => row.fetch(:id), "ok" => true, "positions" => positions, "failed" => [] }
rescue KeyError
  { "id" => row.fetch(:id), "ok" => false, "failed" => ["unbound"] }
end

parameters = %w[x y]
names = %w[x y z]
rows = []
(0..3).each do |length|
  names.product(names).repeated_permutation(length) do |copies|
    [[], names, %w[y x y], %w[z x]].each do |reads|
      rows << { id: rows.length.to_s, parameters:, copies:, reads: }
    end
  end
end
rows << { id: "zero", parameters: [], copies: [], reads: [] }
oracle(rows, "--origins").zip(rows).each do |answer, input|
  expected = reference(input)
  abort "#{input.inspect}: #{answer.inspect} vs #{expected.inspect}" unless answer == expected
end

base = { id: "control", parameters:, copies: [%w[z x]], reads: %w[z] }
invalid = [
  { parameters: %w[x x] }, { parameters: [""] }, { parameters: [1] },
  { reads: [""] }, { reads: "x" }, { copies: [["x"]] }, { copies: [%w[x y z]] },
  { copies: [["x", ""]] }, { copies: [["x", nil]] }, { unexpected: true }
].map.with_index { |changes, i| base.merge(changes).merge(id: i.to_s) }
payload = (invalid + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--origins", stdin_data: payload)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == invalid.size + 1 && answers.pop == reference(base)
answers.zip(invalid).each do |row, original|
  abort row.inspect unless row.keys.sort == %w[error id] && row.fetch("id") == original.fetch(:id)
end
puts "Passed #{rows.size} origin lookups and #{invalid.size} invalid requests."
