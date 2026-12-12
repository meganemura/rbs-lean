# frozen_string_literal: true

# Check two standalone RBS tuple types. Each witness is replayed as an
# ordinary array, with the same object observed through both types.
require_relative "reader"

module Tuples
  module_function

  def encode(type)
    raise ArgumentError, "expected a fixed tuple" unless type.is_a?(RBS::Types::Tuple)
    type.types.map { |item| Reader.domain(item) }
  end

  def check(cases)
    parsed = cases.map { |c| c.slice(:source, :target).transform_values { |s| Scalars.parse(s) } }
    requests = cases.zip(parsed).map do |c, types|
      types.transform_values { encode(_1) }.merge(id: c.fetch(:id), access: c.fetch(:access))
    end
    rows = oracle(requests, "--tuple")
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                       sample_size: nil, unchecked_classes: [])
    parsed.zip(rows).each do |types, result|
      next if result.fetch("ok")
      witness = result.fetch("witness")
      accepts = ->(xs) { types.transform_values { |type| runtime.value(xs, type) } }
      case result.fetch("failed")
      when ["read"]
        result["runtime"] = accepts.call(witness)
      when ["write"]
        xs = witness.fetch("before").dup
        index = witness.fetch("index")
        raise "out-of-bounds witness" unless index.between?(0, xs.length - 1)
        before = accepts.call(xs)
        xs[index] = witness.fetch("value")
        result["runtime"] = { before:, after: accepts.call(xs) }
      else
        raise "unknown tuple failure"
      end
    end
    rows
  end
end

if $PROGRAM_NAME == __FILE__
  access, source, target = ARGV
  unless ARGV.size == 3 && %w[read shared].include?(access)
    abort "Usage: ruby script/tuples.rb (read|shared) SOURCE TARGET"
  end
  begin
    row = Tuples.check([{ id: "query", source:, target:, access: }]).first
    puts JSON.generate(row)
    exit(row.fetch("ok") ? 0 : 1)
  rescue ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
