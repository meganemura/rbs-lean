# frozen_string_literal: true

require_relative "../script/matrix"

atoms = ["Integer", "String", ["Integer", "String"], [{ literal: 4 }], [{ literal: "雪" }]]
domains = atoms.product([false, true]).map { |type, nullable| { required: true, nullable:, type: } }
universe = [nil, 4, 5, "雪", "x"]
def accepts?(d, x)
  return d[:nullable] if x.nil?
  Array(d[:type]).any? { |t| t.is_a?(Hash) ? t[:literal] == x : t == x.class.name }
end

elements = domains.to_h { |d| [d, universe.select { |x| accepts?(d, x) }] }

requests = matrix(domains, "array").flat_map do |c|
  [{ access: "read" }, { access: "append" }, *(0..3).map { |i| { access: "assign", index: i } }].map do |mode|
    c.merge(mode, id: "#{c[:id]}_#{mode[:access]}#{mode[:index]}")
  end
end
requests.zip(oracle(requests, "--array")).each do |c, row|
  a, b = c.values_at(:source, :target).map { elements.fetch(_1) }
  mutate = lambda do |xs, v|
    xs = xs.dup
    xs[c.fetch(:index, xs.size)] = v
    xs
  end
  samples = (0..3).flat_map { |n| a.repeated_permutation(n).to_a }
  read = samples.all? { |xs| (xs - b).empty? }
  safe = c[:access] == "read" || samples.all? do |xs|
    b.all? { |v| (mutate.call(xs, v) - a).empty? }
  end
  abort row.inspect unless row.fetch("ok") == (read && safe)
  next if row.fetch("ok")
  witness = row.fetch("witness")
  if !read
    abort row.inspect unless row["failed"] == ["read"] && witness.size == 1 &&
                             accepts?(c[:source], witness.first) && !accepts?(c[:target], witness.first)
  else
    value = witness.fetch("value")
    after = mutate.call([], value)
    abort row.inspect unless witness.fetch("before") == [] && witness.fetch("index") == c.fetch(:index, 0) &&
                             accepts?(c[:target], value) && after.any? { !accepts?(c[:source], _1) } &&
                             row.fetch("failed") == [accepts?(c[:source], value) ? "gap" : "write"]
  end
end
valid = requests.first
bad = [valid.merge(access: "unknown"), valid.merge(index: 0), valid.merge(access: "assign"),
       valid.merge(access: "assign", index: -1), valid.merge(access: "assign", index: 0.5),
       valid.merge(source: valid[:source].except(:type)), valid.merge(target: valid[:target].merge(required: false))]
input = (bad + [valid]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--array", stdin_data: input)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == bad.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{requests.size} homogeneous array comparisons and #{bad.size} invalid requests."
