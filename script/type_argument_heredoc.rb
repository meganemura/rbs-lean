# frozen_string_literal: true

require_relative "type_argument_header"

module TypeArgumentHeredoc
  module_function

  HEREDOC = <<~'RUBY'
    <<~TEXT
      #{inner() # $ String
        }
    TEXT
  RUBY

  DOUBLE = <<~'RUBY'
    "#{inner() # $ String
      }"
  RUBY

  SIBLING = <<~'RUBY'
    outer(<<~TEXT, Later.define(
      #{inner() # $ String
        }
    TEXT
      :x
    ))
  RUBY

  OPENER = <<~'RUBY'
    outer(<<~TEXT) # $ String
      #{inner() # $ Integer
        }
    TEXT
  RUBY

  LITERAL = <<~'RUBY'
    <<~'TEXT'
      #{inner() # $ String
        }
    TEXT
  RUBY

  CASES = {
    plain: HEREDOC, quoted: DOUBLE, ordinary: SIBLING.sub("Later", "Other"),
    factory: SIBLING.sub("Later", "Data"), opener: OPENER, literal: LITERAL
  }.freeze

  def frames(text)
    result = []
    visit = lambda do |node, path|
      loc = node.location
      result << { path:, first: loc.start_line, last: loc.end_line }
      node.compact_child_nodes.each_with_index { |child, i| visit.call(child, path + [i]) }
    end
    visit.call(Prism.parse(text).value, [])
    result
  end

  def blocked?(site, frame)
    path = frame.fetch(:path)
    site[:path].take(path.size) == path && !site[:line].between?(frame[:first], frame[:last])
  end

  def inspect_source(text, factory, name)
    input = TypeArgumentOwner.inventory(text)
    locations = frames(text)
    headers = TypeArgumentHeader.scopes(text)
    guards = TypeArgumentGuard.factories(text)
    eligible = input[:sites].reject do |site|
      locations.any? { blocked?(site, _1) } || headers.any? { TypeArgumentHeader.masked?(site, _1) } ||
        guards.any? { TypeArgumentGuard.suppressed?(site, _1) }
    end
    actual = TypeArgumentOwner.attached(text, name, factory)
    TypeArgumentOwner.compare(input.merge(sites: eligible), actual, name)
    input.merge(actual:, frames: locations, guards:, headers:)
  end

  def installed_usage
    root = Gem.loaded_specs.fetch("rbs").full_gem_path
    source = File.read(File.join(root, "lib/rbs/cli.rb"))
    tree = Prism.parse(source).value
    commands = tree.breadth_first_search do |node|
      node.is_a?(Prism::ConstantWriteNode) && node.name == :COMMANDS
    end
    usage = tree.breadth_first_search do |node|
      node.is_a?(Prism::InterpolatedStringNode) && node.opening_loc&.slice == "<<~USAGE"
    end
    expr = usage.parts.grep(Prism::EmbeddedStatementsNode)
    raise expr.inspect unless expr.map { _1.location.slice } == ['#{COMMANDS.join(", ")}']
    opening = usage.opening_loc.start_offset
    ending = usage.closing_loc.end_offset
    [commands.location.slice, source.byteslice(opening...ending), usage.parts]
  end

  def clients
    commands, heredoc, parts = installed_usage
    fragment = parts.grep(Prism::EmbeddedStatementsNode).first.location.slice
    marked = fragment.delete_suffix("}") + " \#$ String\n        }"
    quoted = '"' + parts.map do |part|
      if part.is_a?(Prism::StringNode)
        part.unescaped.dump[1...-1]
      elsif part.is_a?(Prism::EmbeddedStatementsNode)
        marked
      else
        raise part.inspect
      end
    end.join + '"'
    { original: heredoc, with_comment: heredoc.sub(fragment) { marked }, quoted: }.transform_values do |code|
      "class Probe\n  #{commands}\n  def banner\n    #{code}\n  end\nend\n"
    end
  end

  def check_clients(factory)
    signature = "class Probe\n  COMMANDS: Array[Symbol]\n  def banner: () -> String\nend\n"
    clients.transform_values do |text|
      Dir.mktmpdir do |dir|
        Dir.mkdir(File.join(dir, "sig"))
        File.write(File.join(dir, "sig", "probe.rbs"), signature)
        File.write(File.join(dir, "probe.rb"), text)
        File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
        tools = %i[steep scarp].to_h do |checker|
          levels = [false, true].map { |hints| BoundCall.diagnostics(dir, checker, hints).map { _1[:code] }.sort }
          [checker, levels]
        end
        out, err, status = Open3.capture3(Gem.ruby, "-e", text + "\nprint Probe.new.banner\n")
        raise err unless status.success?
        inspect_source(text, factory, "probe.rb").merge(tools:, runtime: out, text:)
      end
    end
  end

  def report
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env:))
    { cases: CASES.to_h { |name, code| [name, inspect_source(code, factory, name.to_s)] },
      clients: check_clients(factory) }
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentRange", "open Rbs.TypeArgumentOwner Rbs.TypeArgumentRange"]
    data.fetch(:cases).merge(data.fetch(:clients)).each do |name, row|
      labels = row[:sites].map { |s| "⟨#{s[:name].dump}, #{s[:path].inspect}, #{s[:line]}⟩" }
      spans = row[:frames].map { |f| "⟨#{f[:path].inspect}, #{f[:first]}, #{f[:last]}⟩" }
      scopes = row[:headers].map do |scope|
        line = scope[:line]
        "⟨#{scope[:path].inspect}, #{line ? "some #{line}" : 'none'}⟩"
      end
      guards = row[:guards].map { |g| "⟨#{g[:path].inspect}, #{g[:first]}, #{g[:last]}⟩" }
      lines << "def #{name}_sites : List Selector := [#{labels.join(', ')}]"
      lines << "def #{name}_frames : List Frame := [#{spans.join(', ')}]"
      lines << "def #{name}_headers : List Rbs.TypeArgumentHeader.Scope := [#{scopes.join(', ')}]"
      lines << "def #{name}_guards : List Rbs.TypeArgumentGuard.Factory := [#{guards.join(', ')}]"
      filtered = "eligible #{name}_frames #{name}_sites"
      filtered = "Rbs.TypeArgumentHeader.eligible #{name}_headers (#{filtered})"
      filtered = "Rbs.TypeArgumentGuard.eligible #{name}_guards (#{filtered})"
      row[:comments].each do |line, _|
        actual = row[:actual].select { _1[:comment] == line }.map { _1[:name] }
        lines << "example : names #{line} (#{filtered}) = #{actual.inspect} := by decide"
      end
    end
    lines.join("\n") + "\n"
  end

end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentHeredoc.report
  puts ARGV == ["--lean"] ? TypeArgumentHeredoc.lean(data) : JSON.pretty_generate(data)
end
