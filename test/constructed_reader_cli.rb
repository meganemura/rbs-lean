# frozen_string_literal: true

require_relative "../script/matrix"

keys = %w[name decl]
slots = %w[N D]
queries = []
expected = []
slots.permutation do |formals|
  slots.repeated_permutation(2) do |vars|
    inputs = keys.zip(vars).to_h
    %w[Symbol Global].repeated_permutation(2) do |arguments|
      bindings = formals.zip(arguments).to_h
      keys.product(keys, keys, slots) do |first, second, reader, output|
        writes = [["@name", first], ["@decl", second]]
        constructor = { parameters: keys, readers: keys.reverse, writes: }
        queries << { id: queries.size.to_s, owner: "Entry", parent: "Entry", constructor:, reader:,
                     inputs:, output:, formals:, arguments: }
        source = writes.to_h.fetch("@#{reader}")
        actual = inputs.fetch(source)
        failures = []
        failures << "routing" if source != reader
        failures << "slot" if actual != output
        a, b = bindings.values_at(actual, output)
        expected << [source, formals.index(actual), formals.index(output), a, b, a == b, failures, failures.empty?]
      end
    end
  end
end
oracle(queries, "--constructed-reader").zip(expected).each do |row, data|
  fields = %w[source input_slot output_slot input_type output_type same_type failed ok]
  abort [row, data].inspect unless row.values_at(*fields) == data
end
base = queries.first
invalid = [{ reader: "unknown" }, { arguments: [] }, { formals: %w[N N] }, { inputs: {} },
           { inputs: { name: "N", typo: "D" } }, { inputs: { name: "X" } }, { output: "X" },
           { parent: "Other" }, { constructor: base[:constructor].merge(writes: []) }, { extra: true }]
data = (invalid.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--constructed-reader", stdin_data: data)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == invalid.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{queries.size} constructed reader projections and #{invalid.size} malformed requests."
