# frozen_string_literal: true

require_relative "../script/matrix"

queries = []
expected = []
# An independent table by name. Exercise both repeated and distinct
# actual arguments and every formal ordering through arity four.
(1..4).each do |n|
  names = %w[N D T X].take(n)
  names.permutation do |parameters|
    %w[TypeName Symbol].repeated_permutation(n) do |arguments|
      mapping = parameters.zip(arguments).to_h
      names.each do |result|
        queries << { id: queries.size.to_s, owner: "Base", parent: "Base", parameters:, result:, arguments: }
        expected << [parameters.index(result), mapping.fetch(result)]
      end
    end
  end
end
oracle(queries, "--generic-reader").zip(expected).each do |row, (i, type)|
  abort row.inspect unless row["ok"] && row["failed"].empty? &&
    row.values_at("owner", "index", "type") == ["Base", i, type]
end
base = queries.first
wrong = oracle([base.merge(parent: "Other")], "--generic-reader").first
abort wrong.inspect unless wrong == { "id" => base[:id], "ok" => false, "failed" => ["owner"] }
bad = [{ parameters: [], arguments: [] }, { parameters: %w[N N], arguments: %w[X Y] },
       { result: "D" }, { parent: "" }, { owner: "" }, { parameters: [""] },
       { arguments: nil }, { arguments: [nil] }, { arguments: [] }, { arguments: [""] },
       { arguments: %w[X Y] }, { extra: 1 }]
input = (bad.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--generic-reader", stdin_data: input)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == bad.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{queries.size} generic reader substitutions, one owner mismatch and #{bad.size} invalid requests."
