# frozen_string_literal: true

# Read a pair of RBS record types and replay every emitted witness
# against the parsed types. Keep missing keys distinct from present nil.
require_relative "scalars"

module Records
  module_function

  def alternatives(type)
    case type
    when RBS::Types::Union then type.types.flat_map { alternatives(_1) }
    when RBS::Types::Optional then [nil, *alternatives(type.type)]
    when RBS::Types::Bases::Nil then [nil]
    else Scalars.atoms(type)
    end
  end

  def encode(record)
    unless record.is_a?(RBS::Types::Record) && !record.all_fields.empty?
      raise ArgumentError, "expected a nonempty record"
    end
    fields = record.all_fields.to_h do |name, (type, required)|
      raise ArgumentError, "expected a nonempty symbol key" unless name.is_a?(Symbol) && !name.empty?
      values = alternatives(type)
      raise ArgumentError, "nil-only field #{name} is unsupported" if values.compact.empty?
      [name, { required: required, nullable: values.include?(nil), type: values.compact }]
    end
    { fields: fields }
  end

  # Use the runtime checker only on present values in this independent
  # check. Its own whole-record behavior is measured separately below.
  def accepts?(runtime, record, row)
    record.all_fields.all? do |name, (type, required)|
      row.key?(name) ? runtime.value(row.fetch(name), type) : !required
    end
  end

  def check(cases)
    parsed = cases.map { |c| c.slice(:source, :target).transform_values { |s| Scalars.parse(s) } }
    requests = cases.zip(parsed).map do |c, types|
      request = types.transform_values { |t| encode(t) }
      keys = request.values.map { |t| t.fetch(:fields).keys.sort }
      raise ArgumentError, "expected the same set of keys" unless keys[0] == keys[1]

      request.merge(id: c.fetch(:id))
    end
    results = oracle(requests)
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                       sample_size: nil, unchecked_classes: [])
    parsed.zip(results).each do |types, result|
      next if result.fetch("ok")

      row = result.fetch("witness").transform_keys(&:to_sym)
      result["presence"] = types.transform_values { |t| accepts?(runtime, t, row) }
      result["runtime"] = types.transform_values { |t| runtime.value(row, t) }
    end
    results
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/records.rb SOURCE TARGET" unless ARGV.size == 2
  begin
    puts JSON.generate(Records.check([{ id: "query", source: ARGV[0], target: ARGV[1] }]).first)
  rescue RBS::ParsingError, ArgumentError => e
    abort e.message
  end
end
