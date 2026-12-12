# frozen_string_literal: true

require "json"
require "open3"

# Independent examples for each observable row. Lean proves the general result.
types = [
  [{ required: true,  nullable: false }, [{ id: 1 }]],
  [{ required: true,  nullable: true  }, [{ id: 1 }, { id: nil }]],
  [{ required: false, nullable: false }, [{ id: 1 }, {}]],
  [{ required: false, nullable: true  }, [{ id: 1 }, {}, { id: nil }]]
]

requests = []
expected = []
types.product(types).each_with_index do |((source, before), (target, after)), index|
  id = "case-#{index}"
  requests << JSON.generate(id:, source:, target:)
  differences = before - after
  failed = differences.map { |row| row.empty? ? "missing_key" : "nil_value" }
  response = { id:, ok: differences.empty?, failed: }
  response[:witness] = differences.first unless differences.empty?
  expected << response
end

# Put bad inputs first so the same process must recover before valid cases.
valid = JSON.parse(requests.first, symbolize_names: true)
bad = [
  ["{", nil],
  ["", nil],
  [JSON.generate(valid.merge(id: 42)), nil],
  [JSON.generate(valid.except(:target)), valid[:id]],
  [JSON.generate(valid.merge(source: { required: "false", nullable: false })), valid[:id]],
  [JSON.generate(valid.merge(target: valid[:target].merge(type: "String"))), valid[:id]],
  [JSON.generate(valid.merge(unknown: true)), valid[:id]]
]
input = (bad.map(&:first) + requests).join("\n")
bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
out, err, status = Open3.capture3(bin, stdin_data: input)
abort err unless status.success?
lines = out.lines.map { |line| JSON.parse(line, symbolize_names: true) }
bad.each do |request, id|
  result = lines.shift
  next if result&.keys&.sort == %i[error id] && result[:id] == id && result[:error].is_a?(String)

  abort "Input #{request.inspect}: expected an error with id #{id.inspect}, got #{result.inspect}"
end
expected.each_with_index do |want, index|
  got = lines.shift
  abort "#{requests[index]}: expected #{want.inspect}, got #{got.inspect}" unless got == want
end
abort "Unexpected extra output" unless lines.empty?
puts "Passed #{expected.size} substitutions and #{bad.size} input errors."
