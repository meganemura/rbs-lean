# frozen_string_literal: true

require_relative "bound_call"
require "prism"
require "steep"

module TypeArgumentOwner
  module_function

  CORPUS = %w[rbs steep].freeze
  CONTROL = {
    nested: "out(inner()) # $ String\n",
    siblings: "one(); two() # $ String\n",
    chain: "outer.inner\n  .finish # $ String\n",
    safe: "receiver&.apply # $ String\n",
    operators: "1 + 2 # $ String\n",
    detached: "1 # $ String\n",
    shifted_end: "outer do\n  inner()\nend # $ String\n",
    after_scope: "module Lib; run(); end # $ String\n",
    utf8: "touch(\"🍵\"); receiver.apply # $ String\n"
  }.freeze

  # Steep applies additional traversal rules for these constructs. Keep
  # measured failures of the ordinary-selector model separate from matches.
  BOUNDARY = {
    data_argument: "Data.define(\n  outer() # $ String\n)\n",
    struct_argument: "Struct.new(\n  outer() # $ String\n)\n",
    default_argument: "def example(arg = outer()) # $ String\nend\n",
    superclass: "class Child < outer() # $ String\nend\n"
  }.freeze

  # Extract facts with Prism, independently of Steep's inserted :tapp nodes.
  # Only ordinary invocations and explicit dot-like calls have a selector.
  def inventory(text)
    parsed = Prism.parse(text)
    raise parsed.errors.map(&:message).join(", ") unless parsed.success?
    comments = parsed.comments.grep(Prism::InlineComment).filter_map do |comment|
      loc = comment.location
      body = loc.slice[/\A\#[ \t]*\$[ \t]*(\S.*)\z/, 1]
      [loc.start_line, body.rstrip] if body
    end
    sites = []
    visit = lambda do |node, path|
      if node.is_a?(Prism::CallNode) && (!node.receiver || node.call_operator_loc) && (loc = node.message_loc)
        line_start = loc.start_offset - loc.start_column
        column = text.byteslice(line_start, loc.start_column).length
        sites << { name: node.name.to_s, line: loc.start_line, column:, path: }
      end
      node.compact_child_nodes.each_with_index { |child, i| visit.call(child, path + [i]) }
    end
    visit.call(parsed.value, []) unless comments.empty?
    { comments:, sites: }
  end

  def attached(text, file, factory)
    source = Steep::Source.parse(text, path: Pathname(file), factory:)
    attached_nodes(source.node)
  end

  def attached_nodes(root)
    result = []
    visit = lambda do |node|
      return unless node.is_a?(Parser::AST::Node)
      if node.type == :tapp
        call, annotation = node.children
        call = call.children.first if %i[block numblock itblock].include?(call.type)
        selector = call.loc.selector
        result << { comment: annotation.line, name: call.children[1].to_s,
                    line: selector.line, column: selector.column }
      end
      node.children.each { visit.call(_1) }
    end
    visit.call(root)
    result
  end

  def observe_source(text, file, factory)
    input = inventory(text)
    actual = attached(text, file, factory)
    compare(input, actual, file)
    input.merge(actual:)
  end

  def compare(input, actual, file)
    expected = input.fetch(:comments).flat_map do |line, _|
      same_line = input.fetch(:sites).select { _1[:line] == line }
      same_line.reject do |site|
        same_line.any? do |outer|
          outer[:path].size < site[:path].size && site[:path].take(outer[:path].size) == outer[:path]
        end
      end.map { _1.slice(:name, :line, :column).merge(comment: line) }
    end
    order = ->(site) { site.values_at(:comment, :line, :column, :name) }
    raise [file, expected, actual].inspect unless expected.sort_by(&order) == actual.sort_by(&order)
  end

  def corpus(factory)
    CORPUS.to_h do |gem|
      spec = Gem.loaded_specs.fetch(gem)
      root = Pathname(spec.full_gem_path)
      sources = root.glob("lib/**/*.rb").sort
      files = sources.filter_map do |file|
        text = file.read
        next unless text.match?(/\#[ \t]*\$/)
        row = observe_source(text, file.relative_path_from(root), factory)
        row.merge(file: file.relative_path_from(root).to_s) unless row[:comments].empty?
      end
      [gem, { version: spec.version.to_s, scanned: sources.size, files: }]
    end
  end

  def lines_definition(source)
    root = Prism.parse(source).value
    root.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :lines }.location.slice
  end

  def buffer_fixture
    path = Gem.loaded_specs.fetch("rbs").full_gem_path
    ruby = File.read(File.join(path, "lib/rbs/buffer.rb"))
    spec = File.read(File.join(path, "sig/buffer.rbs"))
    original = lines_definition(ruby)
    raise original unless original == "def lines\n      ranges.map { self.content[_1] || raise } \#$ String\n    end"
    signature = spec.lines.filter_map { _1.strip if _1.match?(/^    (attr_reader content:|def (lines|ranges):)/) }
    raise signature.inspect unless signature.size == 3
    [original, "class BufferProbe\n  #{signature.join("\n  ")}\n  def keep: [A] (A) -> A\nend\n"]
  end

  def replacement(id)
    case id
    when :start
      "ranges.map do \#$ String\n        self.content[_1] || raise\n      end"
    when :close
      "ranges.map do\n        self.content[_1] || raise\n      end \#$ String"
    when :inner
      "keep(\n        ranges.map { self.content[_1] || raise } \#$ String\n      )"
    when :outer
      "keep(ranges.map { self.content[_1] || raise }) \#$ String"
    else raise id.to_s
    end
  end

  def versions
    original, signature = buffer_fixture
    variants = { original: original }
    %i[start close inner outer].each do |name|
      variants[name] = original.sub("ranges.map { self.content[_1] || raise } \#$ String", replacement(name))
    end
    # A local assignment stops the method's expected return type from
    # supplying the same block context as the explicit type argument.
    %i[start close].each do |name|
      variants[:"#{name}_bad"] = variants.fetch(name).sub("ranges.map", "items = ranges.map")
        .sub("|| raise", "|| 0").sub(/\n    end\z/, "\n      items\n    end")
    end
    sources = variants.transform_values do |method|
      <<~RUBY
        class BufferProbe
          def content = "tea"
          def ranges = [0...3]
          def keep(x) = x
          #{method}
        end
      RUBY
    end
    [sources, signature]
  end

  def runtime(text)
    method = lines_definition(text)
    program = "require 'rbs'\nrequire 'json'\n" + <<~RUBY
      class BufferProbe < RBS::Buffer
        def keep(x) = x
        #{method}
      end
      good = ["", "🍵\\nrbs\\n", "tea"].map do |content|
        BufferProbe.new(name: Pathname("probe"), content:).lines
      end
      bad = BufferProbe.new(name: Pathname("probe"), content: "tea")
      def bad.ranges = [99...100]
      absent = begin
        bad.lines.map(&:upcase)
      rescue RuntimeError, NoMethodError => error
        [error.class.name, error.is_a?(NoMethodError) ? error.name : nil]
      end
      puts JSON.generate([good, absent])
    RUBY
    out, err, status = Open3.capture3(Gem.ruby, "-e", program)
    raise err unless status.success?
    JSON.parse(out)
  end

  def clients(factory)
    sources, signature = versions
    sources.transform_values do |text|
      Dir.mktmpdir do |dir|
        Dir.mkdir(File.join(dir, "sig"))
        File.write(File.join(dir, "sig", "probe.rbs"), signature)
        File.write(File.join(dir, "probe.rb"), text)
        File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
        tools = %i[steep scarp].to_h do |checker|
          [checker, BoundCall.diagnostics(dir, checker, false).map { _1[:code] }.sort]
        end
        type = nil
        trace = BoundCall.trace(dir, text, signature:) do |typing|
          body = typing.source.node.children.last.children.last.children.last
          type = typing.type_of(node: body).to_s
        end
        arguments = trace.values.map { _1.fetch(:arguments) }
        observe_source(text, "probe.rb", factory).merge(tools:, type:, arguments:, runtime: runtime(text))
      end
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: environment))
    boundary = BOUNDARY.transform_values do |text|
      inventory(text).merge(actual: attached(text, "boundary.rb", factory))
    end
    { corpus: corpus(factory), controls: CONTROL.transform_values { observe_source(_1, "control.rb", factory) },
      clients: clients(factory), boundary: }
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentOwner", "open Rbs.TypeArgumentOwner"]
    # Coordinates identify sites for corpus replay. In the seven local
    # edits, each target method name identifies at most one invocation.
    # Both are checked independently before producing the Lean bindings.
    id = ->(site, client) { client ? site[:name] : site.values_at(:name, :line, :column).join(":") }
    sources = data[:corpus].values.flat_map { _1[:files] } + data[:controls].values
    groups = sources.each_with_index.map { |group, i| ["sites#{i}", group, false] }
    groups.concat(data[:clients].map { |name, group| [name, group, true] })
    groups.each do |def_name, group, client|
      sites = group[:sites]
      raise "client site names are ambiguous" if client && sites.map { _1[:name] }.uniq.size != sites.size
      comment_lines = group[:comments].map(&:first)
      relevant = client ? sites : sites.select { comment_lines.include?(_1[:line]) }
      labels = relevant.map { |site| "⟨#{id.call(site, client).dump}, #{site[:path].inspect}, #{site[:line]}⟩" }
      lines << "def #{def_name} : List Selector := [#{labels.join(', ')}]"
      group[:comments].each do |line, _|
        observed = group[:actual].select { _1[:comment] == line }.map { id.call(_1, client) }
        lines << "example : names #{line} #{def_name} = #{observed.inspect} := by decide"
      end
    end
    [[:original, :start, true], [:original, :close, false], [:inner, :outer, false]].each do |before, after, same|
      first = data[:clients].fetch(before).fetch(:comments).first.first
      last = data[:clients].fetch(after).fetch(:comments).first.first
      lines << "example : preserves #{first} #{last} #{before} #{after} = #{same} := by decide"
    end
    data[:boundary].each do |name, group|
      line = group[:comments].first.first
      labels = group[:sites].map { |site| "⟨#{site[:name].dump}, #{site[:path].inspect}, #{site[:line]}⟩" }
      actual = group[:actual].map { _1.fetch(:name) }
      lines << "def #{name} : List Selector := [#{labels.join(', ')}]"
      lines << "example : names #{line} #{name} ≠ #{actual.inspect} := by decide"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentOwner.report
  puts ARGV == ["--lean"] ? TypeArgumentOwner.lean(data) : JSON.pretty_generate(data)
end
