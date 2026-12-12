# frozen_string_literal: true

require_relative "../script/matrix"

def slot(binding, role, call)
  value = if call.key?(role)
            x = call.fetch(role)
            if role == :keyword
              return unless x.fetch(:name) == "name"
              x = x.fetch(:value)
            end
            { "given" => x }
          elsif binding.key?(:default)
            { "default" => binding.fetch(:default) }
          else
            return
          end
  v = value.values.first
  type = binding.fetch(:domain)
  value if v.nil? ? type.fetch(:nullable) : v.class.name == type.fetch(:type)
end

def bind_slots(request, key)
  call = request.fetch(key)
  result = {}
  %i[positional keyword].each do |role|
    result[role.to_s] = slot(request.fetch(role), role, call) or return
  end
  result
end

def reference(request)
  a, b = %i[before after].map { bind_slots(request, _1) }
  if !a || !b
    { "ok" => false, "failed" => ["invalid_call"] }
  elsif a == b
    { "ok" => true, "failed" => [], "bindings" => a }
  else
    equal = a.transform_values(&:values) == b.transform_values(&:values)
    { "ok" => false, "failed" => ["bindings"], "witness" => { "before" => a, "after" => b, "same_values" => equal } }
  end
end

slots = ["String", "Integer"].product([true, false], [:required, nil, "tea", 0]).map do |type, nullable, fallback|
  slot = { domain: { required: true, type:, nullable: } }
  slot[:default] = fallback unless fallback == :required
  slot
end
calls = [{}, { keyword: { name: "unknown", value: 0 } }]
["tea", 0, nil].each do |value|
  calls << { positional: value } << { keyword: { name: "name", value: } } <<
           { positional: value, keyword: { name: "name", value: } }
end
count = 0
slots.each_slice(4) do |part|
  rows = part.product(slots, calls, calls).map.with_index do |(positional, keyword, before, after), i|
    { id: i.to_s, name: "name", positional:, keyword:, before:, after: }
  end
  oracle(rows, "--binding-edit").zip(rows).each do |row, input|
    abort "#{input.inspect}: #{row.inspect}" unless row.except("id") == reference(input)
  end
  count += rows.size
end
slot = { domain: { required: true, type: "String", nullable: true }, default: nil }
base = { id: "check", name: "name", positional: slot, keyword: slot, before: {}, after: {} }
bad = [{ name: "" }, { name: nil }, { positional: {} }, { keyword: slot.merge(default: true) },
       { before: { keyword: {} } }, { after: { keyword: { name: "name" } } },
       { before: { positional: [] } }, { after: { unexpected: nil } }, { extra: nil }]
payload = (bad + [{}]).map { JSON.generate(base.merge(_1)) + "\n" }.join
out, status = Open3.capture2(File.expand_path("../.lake/build/bin/rbs-check", __dir__), "--binding-edit", stdin_data: payload)
answers = out.lines.map { JSON.parse(_1) }
abort out unless status.success? && answers.size == bad.size + 1 && answers.pop.fetch("ok") &&
                 answers.all? { _1.keys.sort == %w[error id] }
puts "Passed #{count} binding comparisons and #{bad.size} invalid requests."
