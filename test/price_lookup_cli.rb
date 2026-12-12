# frozen_string_literal: true

require_relative "../script/matrix"

# Compute an owner map iteratively by copying the parent's effective
# method into an inheriting class. Cover a chain, siblings and a forest.
good = { guards: [{ test: "<", result: nil }], last: 1 }
bad = { guards: [{ test: "<=", result: nil }], last: 1 }
requests = []
expected = []
[[nil, 0, 1, 2], [nil, 0, 0, 1], [nil, 0, nil, 2]].each do |parents|
  choices = parents.map { |p| p ? [nil, good, bad] : [good, bad] }
  choices.first.product(*choices.drop(1)).each do |bodies|
    owners = {}
    descendants = Hash.new { |h, k| h[k] = [k] }
    classes = parents.map.with_index do |p, i|
      owners[i] = bodies[i] ? i : owners.fetch(p)
      if p
        i.times { |j| descendants[j] << i if descendants[j].include?(p) }
      end
      { name: "C#{i}", parent: p && "C#{p}", body: bodies[i] }
    end
    parents.each_index do |target|
      group = { target: "C#{target}", classes: }
      requests << { id: requests.size.to_s, guard: "<", methods: group }
      routes = descendants[target].map { |i| { "receiver" => "C#{i}", "owner" => "C#{owners[i]}" } }
      failure = descendants[target].index { |i| bodies[owners[i]] == bad }
      expected << [routes, failure]
    end
  end
end
oracle(requests, "--guarded-price").zip(expected).each do |row, (routes, failure)|
  witness = failure && { "index" => failure, "amount" => 0 }
  abort [row, routes, failure].inspect unless row["ok"] == failure.nil? && row["routes"] == routes && row["witness"] == witness
end
base = requests.first
root, child = base[:methods][:classes]
broken = [[], [child], [root, root], [child, root], [root.merge(body: nil)], [root.merge(parent: "C0")],
          [root, child.merge(parent: "C1")], [root, child.merge(parent: "Missing")],
          [root, child.except(:body)], [root, child.merge(body: true)], [root, child.merge(name: "")],
          [root, child.merge(parent: 0)], [root, child.merge(extra: true)]]
invalid = broken.map { base.merge(methods: base[:methods].merge(classes: _1)) }
invalid << base.merge(methods: base[:methods].merge(target: "Unknown"))
input = (invalid + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--guarded-price", stdin_data: input)
rows = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && rows.size == invalid.size + 1 && rows.pop.fetch("ok") &&
                 rows.all? { _1.keys.sort == %w[error id] }
puts "Passed #{requests.size} inheritance cases with exact routes and #{invalid.size} invalid inputs."
