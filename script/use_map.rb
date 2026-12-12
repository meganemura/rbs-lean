# frozen_string_literal: true

require "rbs"
require "json"
require "tmpdir"

# A closed experiment. Only the directives and the two classes inside
# Lib change. The reference is always the relative Gone in Kept#value.
module UseMapCheck
  module_function

  VERSION = RBS::VERSION
  STRICT = { "4.2.0" => true, "4.3.0" => false }.fetch(VERSION)
  NAMES = %w[::Gone ::Lib::Gone ::Lib::Other].freeze
  WILD = "use Lib::*"
  RENAME = "use Lib::Other as Gone"
  DIRECTIVES = {
    wildcard: [WILD], early_alias: [RENAME, WILD], late_alias: [WILD, RENAME],
    explicit: ["use Lib::Gone"], plain: []
  }.freeze
  CHILDREN = { both: %w[Other Gone], sibling: %w[Other], empty: [] }.freeze

  def fixture(order, state)
    (DIRECTIVES.fetch(order) + ["module Lib"] +
      CHILDREN.fetch(state).map { "  class #{_1}\n  end" } +
      ["end", "class Gone", "end", "class Kept", "  def value: () -> Gone?", "end"]).join("\n") + "\n"
  end

  # Mirror Environment#resolve_type_names' full type table. Only three
  # class paths can be selected by our fixtures.
  def expansion(env, directives)
    table = RBS::Environment::UseMap::Table.new
    [env.class_decls, env.class_alias_decls, env.type_alias_decls, env.interface_decls].each do |decls|
      table.known_types.merge(decls.keys)
    end
    table.compute_children
    groups = directives.flat_map(&:clauses).map do |clause|
      case clause
      when RBS::AST::Directives::Use::SingleClause
        [[(clause.new_name || clause.type_name.name).to_s, clause.type_name.absolute!.to_s]]
      when RBS::AST::Directives::Use::WildcardClause
        table.children.fetch(clause.namespace.absolute!, []).map { [_1.name.to_s, _1.to_s] }.sort
      else raise "unsupported clause"
      end
    end
    [table, groups]
  end

  def actual_binding(table, directives)
    map = RBS::Environment::UseMap.new(table:)
    directives.flat_map(&:clauses).each { map.build_map(_1) }
    map.resolve?(RBS::TypeName.parse("Gone"))&.to_s
  rescue KeyError => e
    raise unless STRICT && e.key.to_s == "::Lib::"
    :build_error
  end

  def method_type(env)
    resolved = env.resolve_type_names
    definition = RBS::DefinitionBuilder.new(env: resolved).build_instance(RBS::TypeName.parse("::Kept"))
    types = definition.methods.fetch(:value).method_types.map(&:to_s)
    raise "expected one method" unless types.one?
    types.first
  rescue KeyError => e
    raise unless STRICT && e.key.to_s == "::Lib::"
    :build_error
  rescue RBS::NoTypeFoundError => e
    raise unless NAMES.include?(e.type_name.to_s)
    :missing
  end

  def read(text)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "probe.rbs"
      path.write(text)
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      env = RBS::Environment.from_loader(loader)
      _, dirs, decls = RBS::Parser.parse_signature(text)
      table, groups = expansion(env, dirs)
      context = env.resolver_context(decls.fetch(-1))
      fallback = RBS::Resolver::TypeNameResolver.build(env).resolve(RBS::TypeName.parse("Gone"), context:).to_s
      known = NAMES.select { env.class_decls.key?(RBS::TypeName.parse(_1)) }
      binding = actual_binding(table, dirs)
      selected = binding || fallback
      target = known.include?(selected) ? selected : nil
      { groups:, fallback:, known:, binding:, selected:, target:, method_type: method_type(env) }
    end
  end

  def rows
    DIRECTIVES.keys.to_h do |order|
      [order, CHILDREN.keys.to_h { |state| [state, read(fixture(order, state))] }]
    end
  end

  # Emit only closed terms over these three paths, independent of Ruby
  # source or any free-form RBS input.
  def lean_path(value)
    raise "outside the fixture" unless NAMES.include?(value)
    value.delete_prefix("::").split("::").to_json
  end

  def lean(rows)
    lines = ["import Rbs.UseMap", "open Rbs.UseMap"]
    rows.each do |order, states|
      states.each do |state, row|
        name = "#{order}_#{state}"
        groups = row[:groups].map do |group|
          pairs = group.map do |key, value|
            raise "unknown name" unless %w[Other Gone Saved].include?(key)
            "(#{key.to_json}, #{lean_path(value)})"
          end
          "[#{pairs.join(', ')}]"
        end
        known = row[:known].map { lean_path(_1) }
        target = row[:target] ? "some #{lean_path(row[:target])}" : "none"
        lines << "private def #{name} : Snapshot := ⟨[#{groups.join(', ')}], some #{lean_path(row[:fallback])}, [#{known.join(', ')}], #{STRICT}⟩"
        lines << "example : builds #{name} = #{row[:binding] != :build_error} := by decide +kernel"
        if row[:binding] != :build_error
          lines << "example : selected #{name} \"Gone\" = some #{lean_path(row[:selected])} := by decide +kernel"
        end
        lines << "example : target #{name} \"Gone\" [] = #{target} := by decide +kernel"
        next if state == :both
        keep = !row[:target].nil? && row[:target] == states[:both][:target]
        lines << "example : acceptable #{order}_both #{name} \"Gone\" [] = #{keep} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = UseMapCheck.rows
  puts ARGV == ["--lean"] ? UseMapCheck.lean(data) : JSON.pretty_generate(version: RBS::VERSION, data:)
end
