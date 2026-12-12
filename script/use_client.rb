# frozen_string_literal: true

require_relative "reader"
require_relative "validate_use"

# A closed set of nullable reads. Only the selected owner's method
# signature is used to predict the caller diagnostics.
module UseClient
  module_function

  CONFIG = { changed: [:wildcard, "String"], same: [:wildcard, "Integer"],
             alias_last: [:late_alias, "String"] }.freeze
  CALLERS = { read: "Integer?", wide: "(Integer | String)?", strict: "Integer" }.freeze
  CLIENT = <<~RUBY_SOURCE
    class Consumer
      def read(input)
        input.value&.size
      end
      def wide(input)
        input.value&.size
      end
      def strict(input)
        input.value&.size
      end
    end
  RUBY_SOURCE

  def fixture(example, state)
    order, global = CONFIG.fetch(example)
    source = UseMapCheck.fixture(order, state)
    source = source.gsub(/^  class (Gone|Other)$/) { |line| "#{line}\n    def size: () -> Integer" }
    source = source.sub(/^class Gone$/) { |line| "#{line}\n  def size: () -> #{global}" }
    source + "class Consumer\n" +
      CALLERS.map { |name, result| "  def #{name}: (Kept) -> #{result}\n" }.join + "end\n"
  end

  def result(builder, owner, method)
    type = RBS::TypeName.parse(owner)
    entry = builder.build_instance(type).methods.fetch(method)
    raise "unexpected method owner" unless entry.defined_in == type && entry.public?
    Reader.only(entry.method_types, method.to_s).type.return_type
  end

  def observe(example, state)
    text = fixture(example, state)
    raise "invalid fixture" unless ValidateUse.validate(text) == :ok
    row = UseMapCheck.read(text)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "probe.rbs"
      path.write(text)
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      builder = RBS::DefinitionBuilder.new(env: RBS::Environment.from_loader(loader).resolve_type_names)
      receiver = result(builder, "::Kept", :value)
      raise "expected optional receiver" unless receiver.is_a?(RBS::Types::Optional)
      owner = receiver.type.name.to_s
      raise "lookup mismatch" unless owner == row.fetch(:target)
      sizes = row[:known].to_h { |name| [name, Reader.domain(result(builder, name, :size))] }
      consumers = CALLERS.keys.to_h { |key| [key, Reader.domain(result(builder, "::Consumer", key))] }
      expression = sizes.fetch(owner).merge(nullable: true)
      decisions = Reader.inclusions(consumers.transform_values { [expression, _1] })
      row.merge(sizes:, consumers:, decisions:, expression:)
    end
  end

  def rows
    CONFIG.keys.to_h do |example|
      [example, [:both, :sibling].to_h { |s| [s, observe(example, s)] }]
    end
  end

  def domain(d)
    scalar = { ["Integer"] => ".integer", ["String"] => ".string",
               %w[Integer String] => "(.union .integer .string)" }.fetch(d.fetch(:type))
    "⟨#{d.fetch(:nullable)}, #{scalar}⟩"
  end

  def lean(rows)
    lines = ["import Rbs.UseClient", UseMapCheck.lean(rows)]
    rows.each do |example, states|
      states.each do |state, row|
        name = "#{example}_#{state}"
        sizes = row[:sizes].map { |path, d| "(#{UseMapCheck.lean_path(path)}, #{domain(d)})" }
        lines << "private def #{name}_size : Rbs.UseClient.Lookup := fun p => [#{sizes.join(', ')}].lookup p"
        row[:decisions].each do |key, verdict|
          consumer = domain(row[:consumers].fetch(key))
          lines << "example : Rbs.UseClient.check #{name} \"Gone\" #{name}_size #{consumer} = #{verdict.fetch(:included)} := by decide +kernel"
        end
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = UseClient.rows
  puts ARGV == ["--lean"] ? UseClient.lean(data) : JSON.pretty_generate(data)
end
