# frozen_string_literal: true

require_relative "../script/matrix"

def values(field)
  candidates = { "Integer" => [0, 1], "String" => ["", "s"] }
  scalars = Array(field.fetch(:type)).flat_map do |atom|
    atom.is_a?(Hash) ? [atom.fetch(:literal)] : candidates.fetch(atom)
  end
  field.fetch(:nullable) ? [nil, *scalars] : scalars
end

def calls(contract)
  ps = values(contract[:positional]).map { { "positional" => _1 } }
  ks = values(contract[:keyword]).map { { "keyword" => { "name" => contract[:name], "value" => _1 } } }
  ps << {} unless contract[:positional][:required]
  ks << {} unless contract[:keyword][:required]
  ps.product(ks).map { |p, k| p.merge(k) }
end

def field(type, required: true, nullable: false)
  { type:, required:, nullable: }
end

# The base types have two representatives so a literal cannot cover all
# values of its base. These samples cover this generated grammar only.
slots = [field("String", required: false), field("Integer", nullable: true),
         field(["String", "Integer"], nullable: true, required: false),
         field([{ literal: "s" }]), field([{ literal: 0 }], required: false)]
results = [field("String"), field(["String", "Integer"], nullable: true), field([{ literal: 0 }])]
contracts = slots.product(%w[name title], slots, results).map do |positional, name, keyword, result|
  { positional:, name:, keyword:, result: }
end
inputs = contracts.to_h { [_1, calls(_1)] }
outputs = contracts.to_h { [_1, values(_1[:result])] }
reasons = {}
contracts.each_slice(10) do |part|
  requests = part.product(contracts).map.with_index { |(source, target), i| { id: i.to_s, source:, target: } }
  oracle(requests, "--call-shape").zip(requests).each do |row, req|
    source, target = req.values_at(:source, :target)
    missing = inputs.fetch(target) - inputs.fetch(source)
    bad_results = outputs.fetch(source) - outputs.fetch(target)
    expected = missing.empty? && bad_results.empty?
    abort [req, row].inspect unless row.fetch("ok") == expected
    if expected
      abort row.inspect unless row.fetch("failed").empty? && !row.key?("witness")
      next
    end
    reason = row.fetch("failed").fetch(0)
    reasons[reason] = true
    witness = row.fetch("witness")
    args = witness.except("result")
    abort row.inspect unless inputs.fetch(target).include?(args)
    if reason == "result"
      abort row.inspect unless inputs.fetch(source).include?(args) && bad_results.include?(witness.fetch("result"))
    else
      abort row.inspect unless !witness.key?("result") && missing.include?(args)
    end
  end
end
expected = %w[keyword_name positional_required positional_nil positional_type keyword_required keyword_nil keyword_type result]
abort reasons.inspect unless reasons.keys.sort == expected.sort

contract = contracts.first
base = { id: "test", source: contract, target: contract }
invalid = [
  { name: "" }, { name: false }, { keyword: nil }, { positional: {} }, { other: "" },
  { positional: field("Object") }, { result: field("String", required: false) }
]
payload = (invalid + [{}]).map { JSON.generate(base.merge(source: contract.merge(_1))) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--call-shape", stdin_data: payload)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == invalid.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{contracts.size**2} call shape comparisons and #{invalid.size} invalid requests."
