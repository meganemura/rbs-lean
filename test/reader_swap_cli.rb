# frozen_string_literal: true

require_relative "../script/matrix"

queries = []
expected = []
types = %w[Symbol TypeName Global]
orders = [[1, 0], [0, 1]]
%w[X Y Z].permutation(2).each do |parameters|
  types.product(types, orders).each do |left, right, origins|
    before = [left, right]
    after = before.values_at(*origins)
    reordered = parameters.reverse
    queries << { id: queries.length.to_s, owner: "Base", parameters:, reordered:, before:, after:, origins: }
    same = parameters.zip(before).to_h == reordered.zip(after).to_h
    universal = types.product(types).all? do |args|
      parameters.zip(args).to_h == reordered.zip(args.values_at(*origins)).to_h
    end
    expected << [same, universal, same ? [] : parameters]
  end
end
oracle(queries, "--reader-swap").zip(expected).each do |row, verdict|
  abort [row, verdict].inspect unless row.values_at("ok", "universal", "failed") == verdict
end
base = queries.find { _1[:before] != _1[:after] }
bad = [{ reordered: base.fetch(:parameters) }, { parameters: %w[X X], reordered: %w[X X] },
       { owner: "" }, { before: ["T"] }, { after: ["T", ""] }, { origins: [0, 1] },
       { origins: [-1, 1] }, { origins: [1, 1] }, { origins: [1] }, { origins: nil }, { extra: true }]
input = (bad.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--reader-swap", stdin_data: input)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == bad.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{queries.size} reader reorder checks and #{bad.size} invalid requests."

without_history = queries.map { _1.except(:origins) }
oracle(without_history, "--reader-swap").zip(without_history).each do |row, query|
  compatible = orders.select { query[:before].values_at(*_1) == query[:after] }
  abort row.inspect unless row["possible"].sort == compatible.sort && row["ok"] == compatible.include?([1, 0]) &&
    !row.key?("universal")
end
unexpected = base.except(:origins).merge(after: %w[Unrelated Type])
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--reader-swap",
                            stdin_data: JSON.generate(unexpected) + "\n")
abort out unless status.success? && JSON.parse(out).keys.sort == %w[error id]
puts "Reconstructed all possible orders for #{without_history.size} file projections and rejected an unrelated edit."
