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

# Independent copy interpreter. Compare all initial signs, including the
# cases where the two different inputs happen to agree.
programs = [
  [[], "n"], [[], "other"], [[%w[saved n], %w[n other]], "saved"],
  [[%w[saved n], %w[n other]], "n"], [[%w[n other], %w[saved n]], "saved"],
  [[%w[saved n], %w[n other], %w[other saved]], "other"],
  [[%w[saved other], %w[other n], %w[n saved]], "n"]
]
def copied(flow, values)
  locals = flow[:parameters].zip(values).to_h
  flow[:copies].each { |dst, src| locals[dst] = locals.fetch(src) }
  locals.fetch(flow[:reads].first)
end
requests = []
indices = []
programs.each do |copies, name|
  flow = { parameters: %w[n other], checked: "n", copies:, reads: [name] }
  %w[< <= == != >= >].each do |guard|
    methods.each_index.to_a.repeated_permutation(2) do |pair|
      requests << { id: requests.size.to_s, guard:, methods: methods.values_at(*pair), flow: }
      indices << pair
    end
  end
end
oracle(requests, "--guarded-price").zip(requests, indices).each do |reply, request, pair|
  flow = request[:flow]
  guard = request[:guard]
  fails = lambda do |args, mask|
    !args.first.public_send(guard, 0) && mask[(copied(flow, args) <=> 0) + 1] == 1
  end
  safe = signs.product(signs).none? { |args| pair.any? { |mask| fails.call(args, mask) } }
  abort [reply, request].inspect unless reply.fetch("origin") == copied(flow, [0, 1]) && reply["ok"] == safe
  if safe
    abort reply.inspect unless reply["failed"].empty? && !reply.key?("witness")
  else
    w = reply.fetch("witness")
    args = w.fetch("inputs")
    abort reply.inspect unless reply["failed"] == ["nil_result"] && args.size == 2 &&
      w.fetch("amount") == copied(flow, args) && fails.call(args, pair.fetch(w.fetch("index")))
  end
end
base = requests.first
bad = [{ checked: "unknown" }, { checked: nil }, { reads: [] }, { reads: ["unset"] },
       { reads: %w[n n] }, { parameters: %w[n n] }, { parameters: [] }, { parameters: [""] },
       { copies: [%w[saved unset]] }, { copies: [%w[n]] }, { extra: 0 }]
queries = bad.map { base.merge(flow: base[:flow].merge(_1)) } + [base]
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--guarded-price",
                            stdin_data: queries.map { JSON.generate(_1) + "\n" }.join)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == bad.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{requests.size} guarded copy comparisons and #{bad.size} invalid requests."
