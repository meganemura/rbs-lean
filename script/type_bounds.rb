# frozen_string_literal: true

require_relative "validate_use"

# Closed probe. All references spell Lib::Gone or ::Lib::Gone in a file
# with a root Lib, no imports and no competing nested Lib.
module TypeBounds
  module_function

  PATH = "::Lib::Gone"
  SLOTS = { method_upper: "<", method_lower: ">", class_upper: "<",
            class_lower: ">", class_default: "=", result: nil }.freeze
  CLIENT = <<~RUBY_SOURCE
    class Kept
      def value = nil
    end
    class Caller
      def read(input) = input.value
    end
  RUBY_SOURCE

  def fixture(slot, spelling, state)
    text = UseMapCheck.fixture(:plain, state)
    operator = slot == :method_default ? "=" : SLOTS.fetch(slot)
    owner = "Kept"
    if slot.to_s.start_with?("class_")
      text = text.sub("class Kept", "class Kept[X #{operator} #{spelling}]")
      owner = "Kept[untyped]" unless slot == :class_default
      result = "() -> X?"
    elsif slot == :result
      result = "() -> #{spelling}?"
    else
      result = "[X #{operator} #{spelling}] () -> X?"
    end
    text.sub("() -> Gone?", result) + "class Caller\n  def read: (#{owner}) -> Object?\nend\n"
  end

  def kept(decls)
    found = decls.grep(RBS::AST::Declarations::Class).select { _1.name.absolute!.to_s == "::Kept" }
    raise "ambiguous Kept" unless found.one?
    found.first
  end

  def project(decl)
    mt = decl.members.first.overloads.first.method_type
    params = mt.type_params + decl.type_params
    direct = {}
    params.each do |param|
      { upper: param.upper_bound_type, lower: param.lower_bound_type, default: param.default_type }.each do |slot, type|
        direct[slot] = type.to_s if type
      end
    end
    method_bounds = []
    mt.map_type_bound { |type| method_bounds << type.to_s; type }
    all_bounds = []
    params.each { |param| param.map_type { |type| all_bounds << type.to_s; type } }
    ordinary = mt.each_type.map(&:to_s)
    { ordinary:, method_bounds:, all_bounds:, direct: }
  end

  def built(env)
    definition = RBS::DefinitionBuilder.new(env:).build_instance(RBS::TypeName.parse("::Kept"))
    definition.methods.fetch(:value).method_types.fetch(0).to_s
  rescue RBS::NoTypeFoundError => e
    raise unless e.type_name.absolute!.to_s == PATH
    :missing
  end

  def observe(slot, spelling, state)
    text = fixture(slot, spelling, state)
    parsed = project(kept(RBS::Parser.parse_signature(text).last))
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "test.rbs"
      path.write(text)
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      env = RBS::Environment.from_loader(loader).resolve_type_names
      decl = kept(env.each_rbs_source.flat_map(&:declarations))
      resolved = project(decl)
      exists = env.class_decls.key?(RBS::TypeName.parse(PATH))
      { slot:, spelling:, state:, parsed:, resolved:, exists:, built: built(env),
        validated: ValidateUse.validate(text) }
    end
  end

  def rows
    SLOTS.keys.product([PATH.delete_prefix("::"), PATH], [:both, :sibling]).map do |slot, spelling, state|
      observe(slot, spelling, state)
    end
  end

  def names(types)
    types.filter_map do |type|
      next if type == "X?"
      name = type.delete_suffix("?")
      raise "unexpected path" unless [PATH, PATH.delete_prefix("::")].include?(name)
      PATH
    end
  end

  def lean(rows)
    lines = ["import Rbs.TypeBounds", "open Rbs.TypeBounds"]
    rows.each do |row|
      projection = row[:resolved]
      known = row[:exists] ? [PATH] : []
      ordinary = names(projection[:ordinary])
      params = names(projection[:all_bounds])
      lines << "-- #{row[:slot]} #{row[:spelling]} #{row[:state]}"
      lines << "example : present #{ordinary.to_json} [\"#{PATH}\"] = #{row[:slot] == :result} := by decide +kernel"
      lines << "example : present #{(ordinary + params).to_json} [\"#{PATH}\"] = true := by decide +kernel"
      lines << "example : present #{known.to_json} #{(ordinary + params).to_json} = #{row[:state] == :both} := by decide +kernel"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeBounds.rows
  puts ARGV == ["--lean"] ? TypeBounds.lean(data) : JSON.pretty_generate(version: RBS::VERSION, data:)
end
