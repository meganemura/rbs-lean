# frozen_string_literal: true

require_relative "../script/matrix"

keys = %w[a b]
queries = []
expected = []
keys.repeated_permutation(2) do |writes|
  constructor = { parameters: keys.reverse, readers: keys, writes: keys.map { "@#{_1}" }.zip(writes) }
  keys.repeated_permutation(2) do |ds|
    defaults = keys.zip(ds).to_h
    %w[old local].product(keys).repeated_permutation(2) do |fs|
      forward = keys.zip(fs).to_h
      group = [[], ["a"], ["b"], keys.reverse].map do |supplied|
        queries << { id: queries.size.to_s, constructor:, defaults:, forward:, supplied: }
        locals = keys.to_h { |k| [k, supplied.include?(k) ? ["supplied", k] : ["old", defaults[k]]] }
        kwargs = forward.transform_values { |kind, k| kind == "old" ? ["old", k] : locals[k] }
        sources = writes.map { kwargs.fetch(_1) }
        ok = sources == keys.map { [supplied.include?(_1) ? "supplied" : "old", _1] }
        [sources, ok, ok ? [] : ["routing"]]
      end
      expected.concat(group.map { |row| row + [group.all? { _1[1] }] })
    end
  end
end
answers = oracle(queries, "--keyword-update")
answers.zip(expected).each do |row, want|
  abort row.inspect unless row.values_at("sources", "ok", "failed", "universal") == want
end
base = queries.last
invalid = [{ constructor: base[:constructor].merge(writes: []) }, { supplied: ["a", "a"] },
           { supplied: ["typo"] }, { forward: {} }, { forward: base[:forward].merge("a" => ["old", "bad"]) },
           { forward: base[:forward].merge("a" => ["other", "b"]) }, { defaults: {} },
           { defaults: { a: "c", b: "b" } }, { defaults: { a: "a", c: "b" } }, { extra: true }]
data = (invalid.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--keyword-update", stdin_data: data)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == invalid.size + 1 && rows.pop == answers.last &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{queries.size} update calls, #{queries.size / 4} universal comparisons and #{invalid.size} malformed requests."
