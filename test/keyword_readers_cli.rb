# frozen_string_literal: true

require_relative "../script/matrix"

parameters = %w[name decl context]
requests = []
expected = []
parameters.permutation do |keywords|
  parameters.repeated_permutation(3) do |origins|
    writes = parameters.zip(origins).map { |dst, src| ["@#{dst}", src] }
    # Prepend a stale assignment to check that the last write wins.
    writes.unshift(["@name", "context"])
    parameters.permutation do |readers|
      requests << { id: requests.size.to_s, parameters:, keywords:, writes:, readers: }
      fields = {}
      writes.each { |field, src| fields[field] = src }
      sources = readers.map { |name| fields.fetch("@#{name}") }
      expected << [readers == sources, sources]
    end
  end
end
oracle(requests, "--keyword-readers").zip(expected).each do |row, (ok, sources)|
  abort row.inspect unless row["ok"] == ok && row["sources"] == sources && row["failed"] == (ok ? [] : ["routing"])
end
base = requests.fetch(expected.index { |ok, _| ok })
invalid = [parameters.drop(1), parameters + ["extra"], %w[name decl typo]]
oracle(invalid.map { base.merge(keywords: _1) }, "--keyword-readers").each do |row|
  abort row.inspect unless !row["ok"] && row["failed"] == ["keywords"] && !row.key?("sources")
end
bad = [{ readers: [] }, { readers: ["missing"] }, { readers: %w[name name] },
       { parameters: parameters * 2 }, { keywords: parameters * 2 }, { keywords: ["@name"] },
       { writes: [] }, { writes: [["@name", "unknown"]] }, { writes: [["name", "name"]] },
       { writes: [["@name"]] }, { extra: true }]
data = (bad.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--keyword-readers", stdin_data: data)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == bad.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{requests.size} keyword reader routes, three bad calls and #{bad.size} malformed requests."
