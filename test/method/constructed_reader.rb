# frozen_string_literal: true

require_relative "../../script/constructed_reader"

expected = {
  original: [], type_only: %w[slot], assignment_only: %w[routing slot],
  both: %w[routing], equal_control: %w[slot]
}
seen = []
total = 0
ConstructedReader.each_variant do |label, ruby, env, rows|
  seen << label
  abort rows.inspect unless rows.size == 12 && rows.map { _1.fetch("id") }.uniq.size == 12
  rows.each do |row|
    receiver, reader = row["id"].split("#")
    failures = reader == "name" ? expected.fetch(label) : []
    masked = label == :equal_control && receiver.end_with?("::GlobalEntry") && reader == "name"
    abort row.inspect unless row["failed"] == failures && row["ok"] == failures.empty? &&
      row["same_type"] == (masked || !failures.include?("slot"))
  end

  # The source is the installed gem or the fixed one-line assignment
  # mutation. Execute only its SingleEntry class, in an isolated module.
  scope = Module.new
  scope.module_eval(SingleEntry.parsed_family(ruby).first.slice)
  klass = scope.const_get(:SingleEntry, false)
  builder = RBS::DefinitionBuilder.new(env:)
  runtime = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
  entries = SingleEntry::TABLES.flat_map { env.public_send(_1).values }.group_by { "::#{_1.class.name}" }
  abort entries.keys.inspect unless entries.keys.sort == rows.map { _1["id"].split("#").first }.uniq.sort
  entries.each do |receiver, samples|
    definition = builder.build_instance(RBS::TypeName.parse(receiver))
    keys = %i[name decl context]
    inputs = EntryConstruction.keywords(EntryConstruction.contract(definition, :initialize), keys)
    results = SingleEntry::MEMBERS.to_h { [_1, EntryConstruction.contract(definition, _1).type.return_type] }
    checks = SingleEntry::MEMBERS.to_h { |k| [k, rows.find { _1["id"] == "#{receiver}##{k}" }] }
    # Symbol/Symbol is a synthetic type layout. Its second argument
    # needs a Symbol value rather than the real Global declaration.
    if label == :equal_control && receiver.end_with?("::GlobalEntry")
      samples = [env.global_decls.values.first.class.new(name: :left, decl: :right, context: nil)]
    end
    samples.each do |sample|
      args = keys.to_h { [_1, sample.instance_variable_get(:"@#{_1}")] }
      abort "inadmissible sample" unless keys.all? { runtime.value(args[_1], inputs[_1]) }
      obj = klass.new(**args)
      checks.each do |key, row|
        value = obj.public_send(key)
        abort row.inspect unless value.equal?(args.fetch(row.fetch("source").to_sym)) &&
          value.equal?(args.fetch(key)) == !row["failed"].include?("routing") &&
          runtime.value(value, results.fetch(key)) == row.fetch("same_type")
        total += 1
      end
    end
  end
end
abort seen.inspect unless seen == expected.keys
puts "Constructed readers: #{seen.size * 12} generic projections, #{total} CRuby reads with admitted inputs."
puts "A matching result type hid a wrong object. Equal argument types hid a different formal slot."
