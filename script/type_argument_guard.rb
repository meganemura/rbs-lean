# frozen_string_literal: true

require_relative "type_argument_owner"

module TypeArgumentGuard
  module_function

  CASES = {
    first: "Data.define( # $ String\n  inner()\n)\n",
    interior: "Data.define(\n  inner() # $ String\n)\n",
    last: "Data.define(\n  inner()) # $ String\n",
    struct: "Struct.new(\n  inner() # $ String\n)\n",
    root: "::Data.define(\n  inner() # $ String\n)\n",
    qualified: "Lib::Data.define(\n  inner() # $ String\n)\n",
    alias: "Factory = Data\nFactory.define(\n  inner() # $ String\n)\n",
    safe: "Data&.define(\n  inner() # $ String\n)\n",
    block: "Data.define(:x) do\n  inner() # $ String\nend\n",
    arg_with_block: "Data.define(\n  inner() # $ String\n) do\n  body()\nend\n",
    header_and_body: "Data.define(\n  inner() # $ String\n) do\n  body() # $ Integer\nend\n",
    nested: "outer(Data.define(\n  inner() # $ String\n))\n",
    same_selector: "Other.define(\n  inner() # $ String\n)\n",
    unparenthesized: "Data.define \\\n  inner() # $ String\n"
  }.freeze

  HEREDOC = <<~'RUBY'
    outer(<<~TEXT, FACTORY.define(
      #{inner() # $ String
        }
    TEXT
      :x
    ))
  RUBY

  FACTORY_METHOD = { Data: :define, Struct: :new }.freeze

  SIGNATURE = <<~RBS
    class Probe
      def pick: [A] (A) -> A
      def build: () -> untyped
    end
  RBS

  def bare_constant(node)
    case node
    when Prism::ConstantReadNode then node.name
    when Prism::ConstantPathNode then node.name unless node.parent
    end
  end

  def factory?(node)
    node.is_a?(Prism::CallNode) && !node.safe_navigation? &&
      FACTORY_METHOD[bare_constant(node.receiver)] == node.name
  end

  # Prism includes the block in a CallNode. Use the end of the send,
  # which is the closing parenthesis or the last argument without it.
  def factories(text)
    result = []
    visit = lambda do |node, path|
      if factory?(node)
        finish = node.closing_loc || node.arguments&.location || node.message_loc
        result << { path:, first: node.location.start_line, last: finish.end_line }
      end
      node.compact_child_nodes.each_with_index { |c, i| visit.call(c, path + [i]) }
    end
    visit.call(Prism.parse(text).value, [])
    result
  end

  def suppressed?(site, factory)
    line, path = site.values_at(:line, :path)
    base = factory[:path]
    factory[:first] < line && line < factory[:last] &&
      base.size < path.size && path.take(base.size) == base
  end

  def inspect_source(text, factory, name)
    input = TypeArgumentOwner.inventory(text)
    guards = factories(text)
    eligible = input[:sites].reject { |site| guards.any? { suppressed?(site, _1) } }
    actual = TypeArgumentOwner.attached(text, name, factory)
    TypeArgumentOwner.compare(input.merge(sites: eligible), actual, name)
    input.merge(guards:, actual:)
  end

  def installed_fields
    configs = {
      data: ["steep", "lib/steep/locator.rb", :NodeResult, %w[:node :parents]],
      struct: ["rbs", "lib/rbs/test.rb", :CallTrace, %w[:method_name :method_call :block_calls :block_given]]
    }
    configs.transform_values do |gem, path, field, expected|
      spec = Gem.loaded_specs.fetch(gem)
      root = Prism.parse_file(File.join(spec.full_gem_path, path)).value
      declaration = root.breadth_first_search { _1.is_a?(Prism::ConstantWriteNode) && _1.name == field }
      call = declaration.value
      args = call.arguments.arguments
      fields = args.take_while { _1.is_a?(Prism::SymbolNode) }.map { _1.location.slice }
      options = args.drop(fields.size).map { _1.location.slice }
      option_shape = gem == "rbs" ? ["keyword_init: true"] : []
      raise call.inspect unless factory?(call) && fields == expected && options == option_shape
      { source: call.location.slice, factory: "#{call.receiver.location.slice}.#{call.name}", fields:, options: }
    end
  end

  def reformat(info, final)
    leading = info.fetch(:fields)[0...-1].map { "#{_1},\n    " }.join
    final_arg = "pick(#{info.fetch(:fields).last})"
    options = info.fetch(:options)
    trailing = if final
                 "#{([final_arg] + options).join(', ')}) \#$ String"
               elsif options.empty?
                 "#{final_arg} \#$ String\n  )"
               else
                 "#{final_arg}, \#$ String\n    #{options.join(', ')}\n  )"
               end
    <<~RUBY
      class Probe
        def pick(value) = value
        def build
          #{info.fetch(:factory)}(
            #{leading}#{trailing}
        end
      end
    RUBY
  end

  def runtime(info, text)
    ruby = <<~RUBY
      require "json"
      #{text}
      actual = Probe.new.build
      original = #{info.fetch(:source)}
      contents = actual.members.each_with_index.to_h { |name, i| [name, "value-\#{i}"] }
      puts JSON.generate([actual.members, actual.new(**contents).to_h, original.new(**contents).to_h])
    RUBY
    out, err, status = Open3.capture3(Gem.ruby, "-e", ruby)
    raise err unless status.success?
    JSON.parse(out)
  end

  def clients(factory)
    installed_fields.flat_map do |kind, info|
      [false, true].map do |final|
        name = :"#{kind}_#{final ? 'last' : 'interior'}"
        text = reformat(info, final)
        row = Dir.mktmpdir do |dir|
          Dir.mkdir(File.join(dir, "sig"))
          File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
          File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
          File.write(File.join(dir, "probe.rb"), text)
          tools = %i[steep scarp].to_h do |checker|
            [checker, BoundCall.diagnostics(dir, checker, false).map { _1[:code] }.sort]
          end
          trace = BoundCall.trace(dir, text, signature: SIGNATURE)
          inspect_source(text, factory, name.to_s).merge(
            fields: info[:fields], tools:, arguments: trace.values.map { _1.fetch(:arguments) },
            runtime: runtime(info, text)
          )
        end
        [name, row]
      end
    end.to_h
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: environment))
    cases = CASES.to_h { |name, source| [name, inspect_source(source, factory, name.to_s)] }
    # Interpolated heredoc calls can be physically inside a later
    # sibling's range without being in its AST. Neither spelling below
    # attaches the comment, including the ordinary factory control.
    boundary = %w[Data Other].to_h do |receiver|
      source = HEREDOC.sub("FACTORY", receiver)
      [:"heredoc_#{receiver.downcase}", TypeArgumentOwner.inventory(source).merge(
        guards: factories(source), actual: TypeArgumentOwner.attached(source, "heredoc.rb", factory)
      )]
    end
    { cases:, clients: clients(factory), boundary: }
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentGuard", "open Rbs.TypeArgumentOwner Rbs.TypeArgumentGuard"]
    examples = data.fetch(:cases).merge(data.fetch(:clients)).merge(data.fetch(:boundary))
    examples.each do |name, row|
      labels = row[:sites].map do |site|
        "⟨#{site[:name].dump}, #{site[:path].inspect}, #{site[:line]}⟩"
      end
      guards = row[:guards].map { |g| "⟨#{g[:path].inspect}, #{g[:first]}, #{g[:last]}⟩" }
      lines << "def #{name} : List Selector := [#{labels.join(', ')}]"
      lines << "def #{name}_guards : List Factory := [#{guards.join(', ')}]"
      row[:comments].each do |line, _|
        actual = row[:actual].select { _1[:comment] == line }.map { _1[:name] }
        relation = data[:boundary].key?(name) ? "≠" : "="
        lines << "example : names #{line} (eligible #{name}_guards #{name}) #{relation} #{actual.inspect} := by decide"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentGuard.report
  puts ARGV == ["--lean"] ? TypeArgumentGuard.lean(data) : JSON.pretty_generate(data)
end
