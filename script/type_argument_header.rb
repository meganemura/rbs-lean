# frozen_string_literal: true

require_relative "type_argument_guard"

module TypeArgumentHeader
  module_function

  CASES = {
    default_early: "def example(\n  arg = outer() # $ String\n)\nend\n",
    default_last: "def example(\n  arg = outer()) # $ String\nend\n",
    default_noparen: "def example arg = outer() # $ String\nend\n",
    mixed_same: "def example(arg = outer()); body(); end # $ String\n",
    singleton_default_early: "def self.example(\n  arg = outer() # $ String\n)\nend\n",
    singleton_receiver_one: "def (host()).example # $ String\nend\n",
    singleton_receiver_early: "def (\n  host() # $ String\n).example\nend\n",
    singleton_receiver_w_args: "def (host()).example( # $ String\n  arg = outer()\n)\nend\n",
    singleton_receiver_empty: "def (host()).example( # $ String\n)\nend\n",
    superclass: "class Child < parent() # $ String\nend\n",
    same_class_line: "class Child < parent(); body(); end # $ String\n",
    singleton_class: "class << host() # $ String\nend\n",
    class_path: "class (namespace())::Child # $ String\nend\n",
    module_path: "module (namespace())::Child # $ String\nend\n",
    keyword_default: "def example(\n  arg: outer()) # $ String\nend\n",
    factory_in_default: "def example(\n  arg = Data.define(\n    inner() # $ String\n  )\n)\nend\n"
  }.freeze

  def scopes(text)
    result = []
    visit = lambda do |node, path|
      node.compact_child_nodes.each_with_index do |child, i|
        child_path = path + [i]
        case node
        when Prism::ClassNode, Prism::ModuleNode
          if child.equal?(node.constant_path) || (node.is_a?(Prism::ClassNode) && child.equal?(node.superclass))
            result << { path: child_path, line: nil }
          end
        when Prism::DefNode
          if child.equal?(node.parameters) || child.equal?(node.receiver)
            ending = node.rparen_loc || node.parameters&.location || node.name_loc
            result << { path: child_path, line: ending.end_line }
          end
        end
        visit.call(child, child_path)
      end
    end
    visit.call(Prism.parse(text).value, [])
    result
  end

  def masked?(site, scope)
    path = scope.fetch(:path)
    site[:path].take(path.size) == path && (scope[:line].nil? || scope[:line] == site[:line])
  end

  def inspect_source(text, factory, name)
    input = TypeArgumentOwner.inventory(text)
    hidden = scopes(text)
    guards = TypeArgumentGuard.factories(text)
    eligible = input[:sites].reject do |site|
      hidden.any? { masked?(site, _1) } || guards.any? { TypeArgumentGuard.suppressed?(site, _1) }
    end
    actual = TypeArgumentOwner.attached(text, name, factory)
    TypeArgumentOwner.compare(input.merge(sites: eligible), actual, name)
    input.merge(actual:, scopes: hidden, guards:)
  end

  def installed_case
    path = Pathname(Gem.loaded_specs.fetch("rbs").full_gem_path)
    tree = Prism.parse_file(path.join("lib/rbs/types.rb").to_s).value
    variable = tree.breadth_first_search do |node|
      node.is_a?(Prism::ClassNode) && node.constant_path.slice == "Variable"
    end
    method = variable.body.body.find { _1.is_a?(Prism::DefNode) && _1.name == :free_variables }
    source = method.location.slice
    original = source[/\Adef free_variables\((.*?)\)/, 1]
    raise source unless original == "set = Set.new"
    signature = path.join("sig/types.rbs").read.lines.find { _1.include?("def free_variables: (?Set[Symbol]) -> Set[Symbol]") }.strip
    [source, original, signature]
  end

  def formats(parameter)
    {
      early: "#{parameter} \#$ String\n  )",
      last: "#{parameter}) \#$ String"
    }
  end

  def clients(factory)
    source, parameter, signature = installed_case
    actual = formats(parameter).map do |name, args|
      method = source.sub("(#{parameter})", "(\n    #{args}")
      text = "class Probe\n  def name = :S\n  #{method}\nend\n"
      spec = "class Probe\n  def name: () -> Symbol\n  #{signature}\nend\n"
      runtime = <<~RUBY
        require "rbs"
        require "json"
        class Probe < RBS::Types::Variable
          #{method}
        end
        variable = Probe.new(name: :S, location: nil)
        initial = Set[:T]
        result = variable.free_variables(initial)
        puts JSON.generate([variable.free_variables.to_a, result.to_a, result.equal?(initial)])
      RUBY
      [:"variable_#{name}", [text, spec, runtime]]
    end
    minimal = formats("arg = pick(:x)").map do |name, args|
      text = <<~RUBY
        class Probe
          def pick(value) = value
          def value(
            #{args}
            arg
          end
        end
      RUBY
      spec = "class Probe\n  def pick: [A] (A) -> A\n  def value: (?Symbol) -> Symbol\nend\n"
      runtime = "require 'json'\n#{text}\nputs JSON.generate([Probe.new.value, Probe.new.value(:y)])\n"
      [:"minimal_#{name}", [text, spec, runtime]]
    end
    (actual + minimal).to_h.transform_values do |text, spec, runtime|
      Dir.mktmpdir do |dir|
        Dir.mkdir(File.join(dir, "sig"))
        File.write(File.join(dir, "sig", "probe.rbs"), spec)
        File.write(File.join(dir, "probe.rb"), text)
        File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
        tools = %i[steep scarp].to_h do |checker|
          [checker, BoundCall.diagnostics(dir, checker, false).map { _1[:code] }.sort]
        end
        trace = BoundCall.trace(dir, text, signature: spec)
        out, err, status = Open3.capture3(Gem.ruby, "-e", runtime)
        raise err unless status.success?
        inspect_source(text, factory, "probe.rb").merge(tools:, trace:, runtime: JSON.parse(out))
      end
    end
  end

  def report
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env:))
    controls = CASES.to_h { |name, text| [name, inspect_source(text, factory, name.to_s)] }
    { controls:, clients: clients(factory) }
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentHeader", "open Rbs.TypeArgumentOwner Rbs.TypeArgumentHeader"]
    data.fetch(:controls).merge(data.fetch(:clients)).each do |name, row|
      labels = row[:sites].map { |s| "⟨#{s[:name].dump}, #{s[:path].inspect}, #{s[:line]}⟩" }
      scopes = row[:scopes].map do |scope|
        l = scope[:line]
        "⟨#{scope[:path].inspect}, #{l ? "some #{l}" : 'none'}⟩"
      end
      guards = row[:guards].map { |g| "⟨#{g[:path].inspect}, #{g[:first]}, #{g[:last]}⟩" }
      lines << "def #{name} : List Selector := [#{labels.join(', ')}]"
      lines << "def #{name}_scopes : List Scope := [#{scopes.join(', ')}]"
      lines << "def #{name}_factories : List Rbs.TypeArgumentGuard.Factory := [#{guards.join(', ')}]"
      row[:comments].each do |line, _|
        actual = row[:actual].select { _1[:comment] == line }.map { _1[:name] }
        sites = "eligible #{name}_scopes (Rbs.TypeArgumentGuard.eligible #{name}_factories #{name})"
        lines << "example : names #{line} (#{sites}) = #{actual.inspect} := by decide"
      end
    end
    lines.join("\n") + "\n"
  end

end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentHeader.report
  puts ARGV == ["--lean"] ? TypeArgumentHeader.lean(data) : JSON.pretty_generate(data)
end
