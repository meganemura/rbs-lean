# frozen_string_literal: true

require_relative "../script/matrix"

# Each bit says whether the method can produce nil for one sign. The
# redundant final guard tests the priority of earlier matching branches.
signs = [-1, 0, 1]
methods = 8.times.map do |mask|
  negative, zero, positive = signs.each_index.map { |i| mask[i].zero? ? "amount" : nil }
  { guards: [{ test: "<", result: negative }, { test: "==", result: zero },
             { test: ">", result: positive }, { test: "!=", result: 7 }], last: nil }
end
requests = []
expected = []
%w[< <= == != >= >].each do |guard|
  (1..3).each do |length|
    methods.each_index.to_a.repeated_permutation(length) do |indices|
      requests << { id: requests.size.to_s, guard:, methods: methods.values_at(*indices) }
      expected << indices.each_with_index.filter_map do |mask, index|
        n = signs.find.with_index { |value, bit| mask[bit] == 1 && !value.public_send(guard, 0) }
        { "index" => index, "amount" => n } if n
      end.first
    end
  end
end
oracle(requests, "--guarded-price").zip(expected).each do |reply, witness|
  abort [reply, witness].inspect unless reply["ok"] == witness.nil? && reply["witness"] == witness &&
    reply["failed"] == (witness ? ["nil_result"] : [])
end
base = requests.first
bad = [{ guard: "===" }, { guard: nil }, { methods: [] }, { methods: {} },
       { methods: [methods.first, nil] }, { methods: [{ guards: [], last: "local" }] }, { extra: false }]
data = (bad.map { base.merge(_1) } + [base]).map { JSON.generate(_1) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--guarded-price", stdin_data: data)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == bad.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{requests.size} guarded price requests with exact indices and #{bad.size} invalid requests."
