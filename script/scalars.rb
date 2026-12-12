# frozen_string_literal: true

# Translate a pair of standalone RBS scalar types. The parsed syntax tree
# stays available for independent runtime checks of emitted witnesses.
gem "prism", "2.1.0"
gem "rbs", "4.2.0"
require "rbs"
require "rbs/test"
require_relative "matrix"

module Scalars
  module_function

  def parse(text)
    RBS::Parser.parse_type(text, require_eof: true) or raise ArgumentError, "empty type"
  end

  def atoms(type)
    case type
    when RBS::Types::Union
      return type.types.flat_map { |t| atoms(t) }
    when RBS::Types::ClassInstance
      name = type.name.to_s.delete_prefix("::")
      return [name] if type.args.empty? && %w[Integer String].include?(name)
    when RBS::Types::Literal
      v = type.literal
      return [{ literal: v }] if v.is_a?(Integer) || v.is_a?(String)
    end
    raise ArgumentError, "unsupported scalar type #{type}"
  end

  # Only standalone types can currently denote an empty set. Record
  # fields still use atoms so every other key can supply a filler.
  def expression(type)
    case type
    when RBS::Types::Union then type.types.flat_map { |member| expression(member) }
    when RBS::Types::Intersection then [{ intersection: type.types.map { |member| expression(member) } }]
    else atoms(type)
    end
  end

  def check(cases)
    parsed = cases.map { |c| c.slice(:source, :target).transform_values { |s| parse(s) } }
    requests = cases.zip(parsed).map do |c, types|
      types.transform_values { |t| expression(t) }.merge(id: c.fetch(:id))
    end
    results = oracle(requests, "--scalar")
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                       sample_size: nil, unchecked_classes: [])
    parsed.zip(results).each do |types, result|
      next if result.fetch("ok")

      witness = result.fetch("witness")
      result["runtime"] = types.transform_values { |type| runtime.value(witness, type) }
    end
    results
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/scalars.rb SOURCE TARGET" unless ARGV.size == 2
  begin
    puts JSON.generate(Scalars.check([{ id: "query", source: ARGV[0], target: ARGV[1] }]).first)
  rescue ArgumentError, RBS::ParsingError => e
    abort e.message
  end
end
