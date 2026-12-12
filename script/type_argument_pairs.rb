# frozen_string_literal: true

require_relative "type_argument_heredoc"
require_relative "type_arguments"

module TypeArgumentPairs
  module_function

  SIGNATURE = <<~RBS
    module Left
      type choice = String
    end
    module Right
      type choice = Integer
    end
    class Probe
      def pick: [A, B] (Symbol, ?A, ?B) -> Symbol
      def run: () -> untyped
    end
  RBS

  BASE = <<~RUBY
    class Probe
      def pick(tag, _value = nil, _other = nil) = tag
      def run
        left = pick(:left) # $ String, Integer
        right = pick(:right) # $ Integer, String
        [left, right]
      end
    end
  RUBY

  NESTED = <<~RUBY
    class Probe
      def pick(tag, _value = nil, _other = nil) = tag
      def run
        pick(:outer,
          pick(:inner) # $ Symbol, String
        )
      end
    end
  RUBY

  SCOPE = <<~RUBY
    class Probe
      def pick(tag, _value = nil, _other = nil) = tag
    end
    module Left
      class ::Probe
        def run
          pick(:payload) # $ choice, Symbol
        end
      end
    end
  RUBY

  SIBLINGS = <<~RUBY
    class Probe
      def pick(tag, _value = nil, _other = nil) = tag
      def run
        pick(:left); pick(:right) # $ String, Integer
      end
    end
  RUBY

  def cases
    first = "    left = pick(:left) # $ String, Integer\n"
    second = "    right = pick(:right) # $ Integer, String\n"
    first_swapped = first.sub("String, Integer", "Integer, String")
    second_swapped = second.sub("Integer, String", "String, Integer")
    swapped = BASE.sub(first + second, first_swapped + second_swapped)
    reordered = BASE.sub(first + second, second_swapped + first_swapped)
    { base: BASE,
      same: BASE.sub(first, "    left = pick( # $ String, Integer\n      :left\n    )\n"),
      detached: BASE.sub(first, "    left = pick(\n      :left\n    ) # $ String, Integer\n"),
      swapped:, reordered:, reordered_same: BASE.sub(first + second, second + first),
      nested: NESTED,
      transferred: NESTED.sub(/pick\(:outer,\n.*?\n    \)/m, "pick(:outer, pick(:inner)) # $ Symbol, String"),
      scope: SCOPE, moved: SCOPE.sub("module Left", "module Right"),
      retyped: SCOPE, siblings: SIBLINGS, duplicate: SIBLINGS.sub(":right", ":left") }
  end

  # Fixture calls have a stable literal label independent of source order,
  # selector spelling, annotation coordinates and namespace. Extract the
  # label from Prism and verify the selector coordinates against Steep.
  def identities(text)
    ids = {}
    visit = lambda do |node|
      if node.is_a?(Prism::CallNode) && node.name == :pick
        loc = node.message_loc or raise "missing selector"
        label = node.arguments&.arguments&.first
        raise "unsupported identity" unless label.is_a?(Prism::SymbolNode)
        coordinate = [loc.start_line, loc.start_character_column]
        raise "duplicate selector location" if ids.key?(coordinate)
        ids[coordinate] = label.unescaped
      end
      node.compact_child_nodes.each { visit.call(_1) }
    end
    visit.call(Prism.parse(text).value)
    ids
  end

  def selector(node)
    node = node.children.first while %i[tapp block numblock itblock].include?(node.type)
    loc = node.loc.selector
    [loc.line, loc.column]
  end

  def observe(dir, text, signature, factory, ids: identities(text), &inspect_typing)
    source = TypeArgumentHeredoc.inspect_source(text, factory, "probe.rb")
    result, attached = trace_sites(dir, text, signature, ids:, &inspect_typing)
    raise "attachment disagrees with source parse" unless attached == source[:actual]
    result
  end

  def trace_sites(dir, text, signature, ids:, project_source: nil, &inspect_typing)
    application_type = Steep::AST::Node::TypeApplication.instance_method(:types)
    construction = Steep::TypeConstruction.instance_method(:try_method_type)
    observations = {}
    callers = []
    # Sibling calls on a line may share a TypeApplication. Its stored
    # node can identify the last sibling even during the first call.
    enters = TracePoint.new(:call, :return) do |event|
      if event.event == :call
        frame = event.binding
        callers << [frame.local_variable_get(:node), frame.local_variable_get(:tapp)]
      else
        callers.pop
      end
    end
    reads = TracePoint.new(:return) do |event|
      application = event.self
      call, argument = callers.last
      next unless argument.equal?(application)
      coord = selector(call)
      stored = selector(application.node)
      location = application.type_location
      types = event.return_value
      raise "incomplete type list" unless types.is_a?(Array)
      raise "different source" unless location.buffer.content == text
      slots = TypeArguments.slots(location.source, expected_size: nil)
      raise "different arity" unless types.size == slots.size
      active_factory = event.binding.local_variable_get(:subtyping).factory
      resolved, expanded = types.zip(slots).map do |item, slot|
        span = [item.location.start_pos - location.start_pos, item.location.end_pos - location.start_pos]
        raise "different source range" unless item.location.buffer.equal?(location.buffer) &&
          span == slot[:span] && item.location.source == slot[:source]
        expression = active_factory.deep_expand_alias(item.value) or raise "recursive alias"
        [item.value.to_s, expression.to_s]
      end.transpose
      seen = { site: ids.fetch(coord), stored_site: ids.fetch(stored),
               comment: application.line, payload: location.source, resolved:, expanded: }
      raise "inconsistent repeated observation" unless (observations[coord] ||= seen) == seen
    end
    attached = nil
    enters.enable(target: construction) do
      reads.enable(target: application_type) do
        BoundCall.trace(dir, text, signature:, project_source:) do |typing|
          attached = TypeArgumentOwner.attached_nodes(typing.source.node)
          inspect_typing&.call(typing)
        end
      end
    end
    coordinates = attached.map { _1.values_at(:line, :column) }
    raise [coordinates, observations.keys, text].inspect unless coordinates.sort == observations.keys.sort
    [{ ids: ids.values, sites: coordinates.map { observations.fetch(_1) } }, attached]
  end

  def report
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env:))
    cases.to_h do |name, text|
      signature = name == :retyped ? SIGNATURE.sub("type choice = String", "type choice = Integer") : SIGNATURE
      row = Dir.mktmpdir do |dir|
        Dir.mkdir(File.join(dir, "sig"))
        File.write(File.join(dir, "sig", "probe.rbs"), signature)
        File.write(File.join(dir, "probe.rb"), text)
        File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
        tools = %i[steep scarp].to_h do |checker|
          [checker, BoundCall.diagnostics(dir, checker, false).map { _1[:code] }.sort]
        end
        out, err, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Probe.new.run)\n")
        raise err unless status.success?
        observe(dir, text, signature, factory).merge(tools:, runtime: JSON.parse(out))
      end
      [name, row]
    end
  end
  def lean(data)
    lines = ["import Rbs.TypeArgumentPairs", "open Rbs.TypeArgumentPairs"]
    data.each do |name, row|
      pairs = row[:sites].map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      lines << "def row_#{name} : Entries := [#{pairs.join(', ')}]"
    end
    %i[scope retyped].each do |name|
      pairs = data.fetch(name)[:sites].map { |site| "(#{site[:site].dump}, #{site[:resolved].inspect})" }
      lines << "def resolved_#{name} : Entries := [#{pairs.join(', ')}]"
    end
    lines << <<~LEAN
      example : keys row_base = keys row_swapped := by decide
      example : arguments row_base = (arguments row_swapped).reverse := by decide
      example : compare row_base row_swapped =
          .different "left" (some ["::String", "::Integer"]) (some ["::Integer", "::String"]) := by decide
      example : arguments row_base = arguments row_reordered := by decide
      example : keys row_base = (keys row_reordered).reverse := by decide
      example : compare row_base row_reordered =
          .different "left" (some ["::String", "::Integer"]) (some ["::Integer", "::String"]) := by decide
      example : compare row_base row_same = .preserved := by decide
      example : keys row_base = (keys row_reordered_same).reverse := by decide
      example : compare row_base row_reordered_same = .preserved := by decide
      example : compare row_base row_detached =
          .different "left" (some ["::String", "::Integer"]) none := by decide
      example : compare row_nested row_transferred =
          .different "inner" (some ["::Symbol", "::String"]) none := by decide
      example : compare row_transferred row_nested =
          .different "outer" (some ["::Symbol", "::String"]) none := by decide
      example : keys row_scope = keys row_moved := by decide
      example : compare row_scope row_moved =
          .different "payload" (some ["::String", "::Symbol"]) (some ["::Integer", "::Symbol"]) := by decide
      example : compare resolved_scope resolved_retyped = .preserved := by decide
      example : compare row_scope row_retyped =
          .different "payload" (some ["::String", "::Symbol"]) (some ["::Integer", "::Symbol"]) := by decide
      example : keys row_siblings = ["left", "right"] := by decide
      example : compare row_duplicate row_duplicate = .ambiguous := by decide
    LEAN
    lines.join("\n") + "\n"
  end

end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentPairs.report
  puts ARGV == ["--lean"] ? TypeArgumentPairs.lean(data) : JSON.pretty_generate(data)
end
