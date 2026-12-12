# frozen_string_literal: true

require "rbs"
require "json"
require "tmpdir"
require "open3"

module BoundRename
  module_function

  # This replacement exists only in a separate worker process. Visit the
  # complete root with #sub, including a variable with no children.
  module RootSubstitution
    def rename(params, new_names:)
      raise ArgumentError unless params.size == new_names.size
      subst = RBS::Substitution.build(params.map(&:name), RBS::Types::Variable.build(new_names))
      params.zip(new_names).map do |param, name|
        p = param.map_type { |type| type.sub(subst) }
        RBS::AST::TypeParam.new(name:, variance: p.variance, location: p.location,
          upper_bound: p.upper_bound_type, lower_bound: p.lower_bound_type,
          default_type: p.default_type, unchecked: p.unchecked?)
      end
    end
  end

  ROLES = { upper: "<", lower: ">", default: "=" }.freeze
  FORMS = { direct: "A", array: "Array[A]", optional: "A?" }.freeze

  def scope(params, kind)
    params.map.with_index { |p, i| [p.name.to_s, kind, i] }
  end

  def reference(param, role, scope)
    roots = { upper: param.upper_bound_type, lower: param.lower_bound_type, default: param.default_type }.compact
    raise "unexpected parameter structure" unless roots.keys == [role]
    type = roots.fetch(role)
    wrappers = []
    until type.is_a?(RBS::Types::Variable)
      case type
      when RBS::Types::Optional
        wrappers << :optional
        type = type.type
      when RBS::Types::ClassInstance
        raise "expected Array" unless type.name.absolute!.to_s == "::Array" && type.args.one?
        wrappers << :array
        type = type.args.first
      else raise "expected a variable leaf"
      end
    end
    name = type.name.to_s
    { scope:, wrappers:, name:, slot: scope.assoc(name)&.drop(1) }
  end

  def compare(before, after)
    { before:, after:, same_spelling: before[:name] == after[:name],
      bound: !before[:slot].nil? && before[:slot] == after[:slot] && before[:wrappers] == after[:wrappers] }
  end

  def parse(text)
    RBS::Parser.parse_signature(text).last.first
  end

  def build(text)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "pair.rbs"
      path.write(text)
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      env = RBS::Environment.from_loader(loader).resolve_type_names
      builder = RBS::DefinitionBuilder.new(env:)
      types = builder.build_singleton(RBS::TypeName.parse("::Pair")).methods.fetch(:new).method_types
      raise "unexpected overloads" unless types.one?
      types.first
    end
  end

  def reopening(text)
    build(text)
    :accepted
  rescue RBS::GenericParameterMismatchError
    :mismatch
  end

  def class_case(role, form)
    token = ROLES.fetch(role)
    expr = FORMS.fetch(form)
    original = "class Pair[A, B #{token} #{expr}]\nend\n"
    renamed = "class Pair[P, Q #{token} #{expr.sub(/\bA\b/, 'P')}]\nend\n"
    params = parse(original).type_params
    actual = RBS::AST::TypeParam.rename(params, new_names: [:P, :Q])
    raise "names changed" unless actual.map(&:name) == [:P, :Q]
    old = reference(params.last, role, scope(params, :classParam))
    new_ref = reference(actual.last, role, scope(actual, :classParam))
    { role:, form:, input: params.map(&:to_s), output: actual.map(&:to_s),
      comparison: compare(old, new_ref), reopening: reopening(original + renamed) }
  end

  def initializer(role, form)
    expr = FORMS.fetch(form)
    text = "class Pair[A]\n  def initialize: [A, B #{ROLES.fetch(role)} #{expr}] (A, B) -> void\nend\n"
    decl = parse(text)
    mt = decl.members.first.overloads.first.method_type
    old_scope = scope(mt.type_params, :methodParam) + scope(decl.type_params, :classParam)
    old = reference(mt.type_params.last, role, old_scope)
    generated = build(text)
    params = generated.type_params
    klass, first, second = params.map(&:name)
    raise "unexpected generated parameters" unless params.size == 3 && klass == :A && first != :A && second == :B
    args = generated.type.required_positionals.map { _1.type.name }
    result = generated.type.return_type
    raise "wrong arguments" unless args == [first, second]
    raise "wrong return" unless result.name.to_s == "::Pair" && result.args.map(&:name) == [klass]
    new_scope = scope(params.take(1), :classParam) + scope(params.drop(1), :methodParam)
    new_ref = reference(params.last, role, new_scope)
    { role:, form:, input: mt.to_s, output: generated.to_s, comparison: compare(old, new_ref) }
  end

  def worker(fixed:)
    RBS::AST::TypeParam.singleton_class.prepend(RootSubstitution) if fixed
    classes = ROLES.keys.product(FORMS.keys).map { |r, f| class_case(r, f) }
    methods = [:upper, :lower].product(FORMS.keys).map { |r, f| initializer(r, f) }
    # The second declaration intentionally changes the dependency from
    # the first to the second variable. A correct comparison must fail.
    negative = "class Pair[A, C, B < A]\nend\nclass Pair[P, R, Q < R]\nend\n"
    first, last = RBS::Parser.parse_signature(negative).last.map do |decl|
      reference(decl.type_params.last, :upper, scope(decl.type_params, :classParam))
    end
    { version: RBS::VERSION, classes:, methods:,
      negative: { reopening: reopening(negative), comparison: compare(first, last) } }
  end

  def observations
    [:installed, :root].to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise "worker failed: #{err}" unless status.success?
      [mode, JSON.parse(out, symbolize_names: true)]
    end
  end

  def leaf(name)
    raise "unexpected name" unless /\A[A-Z](?:@\d+)?\z/.match?(name)
    name.to_json
  end

  def term(ref)
    slots = ref[:scope].map do |name, kind, index|
      raise "unexpected slot" unless %w[methodParam classParam].include?(kind) && index.is_a?(Integer)
      "(#{leaf(name)}, .#{kind} #{index})"
    end
    wrappers = ref[:wrappers].map { |s| { "array" => ".array", "optional" => ".optional" }.fetch(s) }
    "⟨[#{slots.join(', ')}], [#{wrappers.join(', ')}], #{leaf(ref[:name])}⟩"
  end

  def lean(rows)
    lines = ["import Rbs.BoundRename", "open Rbs.BoundRename"]
    rows.each_value do |report|
      (report[:classes] + report[:methods] + [report[:negative]]).each do |row|
        check = row.fetch(:comparison)
        lines << "example : check #{term(check[:before])} #{term(check[:after])} = #{check[:bound]} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(BoundRename.worker(fixed: ARGV.fetch(1) == "root"))
  else
    rows = BoundRename.observations
    puts ARGV == ["--lean"] ? BoundRename.lean(rows) : JSON.pretty_generate(rows)
  end
end
