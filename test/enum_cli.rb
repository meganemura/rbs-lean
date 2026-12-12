# frozen_string_literal: true

require "open3"
require "json"

strings = ["unmapped", "雪", ""]
sets = (1..strings.size).flat_map { strings.combination(_1).to_a }
readers = (sets + ["String"]).product([true, false]).map do |values, nullable|
  type = values == "String" ? values : values.map { |literal| { literal: } }
  [{ type:, nullable:, required: true }, values]
end
cases = sets.product(sets + ["String"], readers).map.with_index do |(labels, writer, (reader, accepted)), i|
  # Identity decoding has one outcome for every unknown string. Use a
  # different representative to avoid relying on the checker's choice.
  candidates = writer == "String" ? [*labels, "an unknown"] : writer
  admits = lambda { |s| s.nil? ? reader[:nullable] : accepted == "String" || accepted.include?(s) }
  ok = candidates.all? { |s| admits.call(labels.include?(s) ? s : nil) }
  [{ id: "e-#{i}", labels:, writer:, reader: }, ok, admits]
end

base = cases.first.first
bad = [
  base.except(:writer), base.merge(extra: 1), base.merge(labels: []), base.merge(labels: [nil]),
  base.merge(labels: ["a", "a"]), base.merge(labels: "a"), base.merge(writer: []),
  base.merge(writer: ["a", "a"]), base.merge(writer: [1]), base.merge(writer: "Integer"),
  base.merge(reader: base[:reader].merge(required: false)), base.merge(reader: { type: "String" })
].map { JSON.generate(_1) }
bad << JSON.generate(base).sub('"writer":', '"wr\u0069ter":"String","writer":')

bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
lines = bad + cases.map { |request,| JSON.generate(request) }
out, err, status = Open3.capture3(bin, "--enum", stdin_data: lines.join("\n"))
abort err unless status.success?
rows = out.lines.map { JSON.parse(_1, symbolize_names: true) }
bad.each do |line|
  row = rows.shift
  abort "#{line}: #{row}" unless row.keys.sort == %i[error id] && row[:id] == base[:id] && row[:error].is_a?(String)
end
abort "wrong number of responses" unless rows.size == cases.size
cases.zip(rows).each do |(request, ok, admits), row|
  expected = { id: request[:id], ok:, failed: ok ? [] : ["decoded_value"] }
  unless ok
    written = row.fetch(:witness).fetch(:written)
    abort row.inspect unless written.is_a?(String) && (request[:writer] == "String" || request[:writer].include?(written))
    read = request[:labels].include?(written) ? written : nil
    abort row.inspect if admits.call(read)
    expected[:witness] = { written:, read: }
  end
  abort "#{request}: #{row} != #{expected}" unless row == expected
end
puts "Passed #{cases.size} enum transitions and #{bad.size} input errors."
