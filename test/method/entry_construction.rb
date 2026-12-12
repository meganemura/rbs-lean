# frozen_string_literal: true

require_relative "../../script/entry_construction"

report = EntryConstruction.compare
abort report.inspect unless report[:routing][:identity] && report[:routing][:orders] == 6 &&
  report[:declared][:inputs] == report[:declared][:results] && report[:observed].size == 6
counts = Hash.new(0)
report[:observed].each_value do |row|
  abort row.inspect unless row[:inputs] == row[:results]
  row[:counts].each { |key, value| counts[key] += value }
end
abort counts.inspect unless counts[:inputs] == counts[:constructions] / 2 &&
  counts[:identity] == counts[:constructions] * 3 && counts[:identity] == counts[:results]

source = SingleEntry::SOURCE.read
target = "@name = name"
abort "ambiguous constructor edit" unless source.scan(target).size == 1
mutated = source.sub(target, "@name = decl")
wrong = EntryConstruction.routes(EntryConstruction.project(mutated))
abort wrong.inspect unless !wrong[:identity] && wrong[:sources] == { name: "decl", decl: "decl", context: "context" }
corrected = mutated.sub("@name = decl", "@name = decl; @name = name")
abort "last assignment ignored" unless EntryConstruction.routes(EntryConstruction.project(corrected))[:identity]

# Evaluate only isolated class bodies from the trusted gem fixture and
# this test's fixed mutations. The production adapter executes neither.
def replay_class(text)
  klass, = SingleEntry.parsed_family(text)
  scope = Module.new
  scope.module_eval(klass.slice)
  scope.const_get(:SingleEntry, false)
end
classes = [source, mutated, corrected].map { replay_class(_1) }
env = SingleEntry.environment
builder = RBS::DefinitionBuilder.new(env:)
runtime = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
definition = builder.build_instance(RBS::TypeName.parse("::RBS::Environment::GlobalEntry"))
keys = %i[name decl context]
inputs = EntryConstruction.keywords(EntryConstruction.contract(definition, :initialize), keys)
result = EntryConstruction.contract(definition, :name).type.return_type
entry = env.global_decls.values.first
args = keys.to_h { [_1, entry.public_send(_1)] }
abort "expected conforming inputs" unless keys.all? { runtime.value(args[_1], inputs[_1]) }
keys.permutation.each do |order|
  call = order.to_h { [_1, args[_1]] }
  classes.each_with_index do |klass, i|
    instance = klass.new(**call)
    expected = i == 1 ? args[:decl] : args[:name]
    abort "wrong identity" unless instance.name.equal?(expected) && instance.decl.equal?(args[:decl]) &&
      instance.context.equal?(args[:context])
    abort "wrong result type" unless runtime.value(instance.name, result) == (i != 1)
  end
end
# A bad input can pass through identity routing and violate the result.
invalid = args.merge(name: +"incorrect")
abort if runtime.value(invalid[:name], inputs[:name])
returned = classes.first.new(**invalid).name
abort unless returned.equal?(invalid[:name]) && !runtime.value(returned, result)
# These controls test identity only, outside the GlobalEntry type contract.
same = Object.new
abort unless classes.all? { _1.new(name: same, decl: same, context: nil).name.equal?(same) }
a = +"equal"
b = a.dup
abort unless a == b && !a.equal?(b) && classes[1].new(name: a, decl: b, context: nil).name.equal?(b)

bad = [
  source.sub(target, ""), source.sub(target, "@name = nil"), source.sub(target, "@name = lookup(name)"),
  source.sub(target, "@unknown = name"), source.sub(target, "@name = @decl"),
  source.sub(target, "@name = name if context"), source.sub(target, "name = decl; @name = name"),
  source.sub("initialize(name:, decl:, context:)", "initialize(name: nil, decl:, context:)"),
  source.sub("initialize(name:, decl:, context:)", "initialize(name:, decl:, context:, **rest)")
]
bad.each do |text|
  abort "empty mutation" if text == source
  begin
    EntryConstruction.project(text)
    abort "accepted an unsupported constructor"
  rescue ArgumentError
    next
  end
end
def parse_contract(text, program)
  mod = RBS::Parser.parse_signature(text).last.first
  env = mod.members.find { _1.name.to_s == "Environment" }
  base = env.members.find { _1.name.to_s == "SingleEntry" }
  EntryConstruction.signature(base, program)
end
signature = SingleEntry::SIGNATURE.read
changed = parse_contract(signature.sub("attr_reader name: N", "attr_reader name: D"), report[:program])
abort changed.inspect unless changed[:inputs][:name] == "N" && changed[:results][:name] == "D"
begin
  parse_contract(signature.sub("(name: N,", "(other: N,"), report[:program])
  abort "accepted a missing declared keyword"
rescue ArgumentError
  nil
end
puts "SingleEntry construction: #{counts[:inputs]} inputs, #{counts[:constructions]} constructions, #{counts[:results]} identity and result checks."
puts "Replayed 18 calls on original, misrouted and repaired constructors. Rejected #{bad.size} bodies and one keyword mismatch."
