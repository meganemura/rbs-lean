# frozen_string_literal: true

require_relative "generic_array"
require "scarp"

core = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("array.rbs")
array = Reader.only(RBS::Parser.parse_signature(core.read).last.select { _1.name.to_s == "Array" }, "Array")
param = Reader.only(array.type_params, "element")
abort "changed Array variance" unless array.name.to_s == "Array" && param.unchecked? && param.variance == :covariant
env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                  sample_size: nil, unchecked_classes: [])
types = ["Integer", "String", "Integer?", "String?", "Integer | String", "1", '"tea"', "(Integer | String)?"]
cases = matrix(types.map { "Array[#{_1}]" }, "a")
read, append, assign = [{ access: "read" }, { access: "append" }, { access: "assign", index: 1 }].map do |mode|
  GenericArray.check(cases.map { _1.merge(mode) })
end
[append, assign].each_with_index do |rows, indexed|
  probes = {}
  cases.zip(rows).each do |c, row|
    next if row.fetch("ok") || row.fetch("failed") == ["read"]
    value = row.fetch("witness").fetch("value").inspect
    probes[c[:id]] = indexed.zero? ? "h << #{value}" : "h[1] = #{value}"
  end
  abort "changed mutation count" unless probes.size == (indexed.zero? ? 17 : 22)
  run_steep(cases, render: ->(s) { s }, control: "a1to0", probes:, scarp: true) do |client, rejected|
    cases.zip(read, rows).each do |c, r, row|
      abort "static disagreement: #{c}" unless r.fetch("ok") == !rejected.include?(c[:id])
      s, t = c.values_at(:source, :target).map { Scalars.parse(_1) }
      next if row.fetch("ok")
      w = row.fetch("witness")
      if row.fetch("failed") == ["read"]
        abort row.inspect unless r == row && runtime.value(w, s) && !runtime.value(w, t)
        next
      end
      xs = w.fetch("before").dup
      v = w.fetch("value")
      abort row.inspect unless xs.empty? && runtime.value(xs, s) && runtime.value(xs, t) && runtime.value(v, t.args.first)
      client.public_send("pass_#{c[:id]}", xs)
      expected = indexed.zero? ? [v] : [nil, v]
      abort row.inspect unless xs == expected && !runtime.value(xs, s)
    end
    puts "#{probes.size} unsafe mutations among #{cases.size - rejected.size} accepted calls: #{rows.map { _1.fetch("failed").first }.tally}"
  end
end
["Integer", "[Integer]", "Array", "Array[Integer, Integer]", "Array[untyped]", "Array[Array[Integer]]",
 "Array[nil]", "Custom::Array[String]"].each do |input|
  GenericArray.element(Scalars.parse(input))
  abort "unexpected array input: #{input}"
rescue ArgumentError, RBS::ParsingError
  next
end
