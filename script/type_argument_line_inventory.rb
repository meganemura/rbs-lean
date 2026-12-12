# frozen_string_literal: true

require_relative "type_argument_line_check"
require_relative "type_argument_pairs"

module TypeArgumentLineInventory
  module_function

  def fixture
    sources, signature = TypeArgumentOwner.versions
    text = sources.fetch(:original)
    replacement = <<~'RUBY'.gsub(/^/, "      ")
      items = ranges.map do #$ String
        self.content[_1] || raise
      end
      keep(:left); keep(:right) #$ Symbol, String
      result = keep(items) #$ Array[String], Integer
      result #: Array[String | Integer]
    RUBY
    source = text.sub(/      ranges\.map \{[^\n]*\n/, replacement)
    signature = signature.sub("keep: [A]", "keep: [A, B]")
    raise "different installed Buffer#lines" if source == text
    [source, signature]
  end

  def identities(text)
    result = {}
    visit = lambda do |node|
      if node.is_a?(Prism::CallNode)
        role =
          case node.name
          when :map then "map"
          when :keep
            argument = node.arguments.arguments.fetch(0)
            case argument
            when Prism::SymbolNode then argument.unescaped
            when Prism::LocalVariableReadNode then argument.name.to_s
            end
          end
        if role
          loc = node.message_loc
          key = [loc.start_line, loc.start_character_column]
          raise "duplicate selector location" if result.key?(key)
          result[key] = role
        end
      end
      node.compact_child_nodes.each(&visit)
    end
    visit.call(Prism.parse(text).value)
    raise "unexpected roles" unless result.values.sort == %w[items left map right]
    result
  end

  def project(source, omit:, spans:)
    raw = source.buffer.content
    parser = Parser::Source::Buffer.new(source.path.to_s, 1, source: raw)
    ast, comments = Steep::Source.new_parser.parse_with_comments(parser)
    positions = TypeArgumentLineEndings.raw_boundaries(raw)
    raise "unexpected annotation scope" unless comments.size == 4 && source.mapping.values.flatten.empty?
    typed = {}
    comments.each do |comment|
      first, last = TypeArgumentLineEndings.payload_bounds(comment)
      raw_first, raw_last = positions.fetch(first), positions.fetch(last)
      location = RBS::Location.new(source.buffer, raw_first, raw_last)
      annotation = Steep::AST::Node::TypeAssertion.parse(location) || Steep::AST::Node::TypeApplication.parse(location)
      raise "unrecognized lifted comment" unless annotation
      raise "duplicate comment line" if typed.key?(annotation.line)
      typed[annotation.line] = annotation
      spans << { line: annotation.line, normalized: [first, last - first], raw: [raw_first, raw_last - raw_first],
                 text: location.source }
    end
    typed.delete(omit) if omit
    fixed = Steep::Source.insert_type_node(ast, typed)
    Steep::Source.new(buffer: source.buffer, path: source.path, node: fixed, mapping: source.mapping,
                      comments: source.comments, ignores: source.ignores)
  end

  def assertions(typing)
    rows = []
    visit = lambda do |node|
      next unless node.is_a?(Parser::AST::Node)
      if node.type == :assertion
        operand = node.children.first
        loc = operand.loc.expression
        raise "unexpected assertion operand" unless operand.type == :lvar && operand.children.first == :result
        rows << { expression: operand.children.first.to_s, line: loc.line, column: loc.column,
                  type: typing.type_of(node:).to_s, operand_type: typing.type_of(node: operand).to_s }
      end
      node.children.each(&visit)
    end
    visit.call(typing.source.node)
    rows
  end

  def inspect_call(text, signature, project_comments:, omit: nil)
    ids = identities(text)
    spans = []
    correction = ->(source) { project(source, omit:, spans:) } if project_comments
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      asserted = errors = nil
      pairs, attached = TypeArgumentPairs.trace_sites(dir, text, signature, ids:, project_source: correction) do |typing|
        raise "changed original buffer" unless typing.source.buffer.content == text
        asserted = assertions(typing)
        errors = TypeArgumentLineCheck.diagnostics(typing)
      end
      { pairs:, attached:, asserted:, errors:, spans: }
    end
  end

  def report
    lf, signature = fixture
    crlf = lf.gsub("\n", "\r\n")
    { raw: crlf, normalized: lf,
      lf: inspect_call(lf, signature, project_comments: false),
      crlf: inspect_call(crlf, signature, project_comments: false),
      lifted: inspect_call(crlf, signature, project_comments: true),
      incomplete: inspect_call(crlf, signature, project_comments: true, omit: 10),
      runtime: [lf, crlf].map { TypeArgumentOwner.runtime(_1) } }
  end

  def lean(data)
    lines = ["import Rbs.LineEndings", "import Rbs.TypeArgumentPairs",
             "open Rbs.LineEndings Rbs.TypeArgumentPairs", "set_option maxRecDepth 4096"]
    lines << "def source : List Chunk := chunks (#{data[:raw].codepoints.inspect}.map Char.ofNat)"
    lines << "example : cooked source = #{data[:normalized].codepoints.inspect}.map Char.ofNat := by decide"
    data[:lifted][:spans].each do |span|
      first, count = span.fetch(:normalized)
      raw_first, raw_count = span.fetch(:raw)
      lines << "example : lift source #{first} #{count} = some (#{raw_first}, #{raw_count}) := by decide"
      lines << "example : slice (raw source) #{raw_first} #{raw_count} = #{span[:text].codepoints.inspect}.map Char.ofNat := by decide"
    end
    %i[lf crlf lifted incomplete].each do |name|
      row = data.fetch(name)
      pairs = row[:pairs][:sites].map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      assertions = row[:asserted].map { |site| site.values_at(:expression, :type, :operand_type) }
      lines << "def args_#{name} : Entries := [#{pairs.join(', ')}]"
      lines << "def assertions_#{name} : List (List String) := #{assertions.inspect}"
    end
    lines << <<~LEAN
      example : compare args_lf args_lifted = .preserved := by decide
      example : compare args_lf args_crlf = .different "map" (some ["::String"]) none := by decide
      example : compare args_lf args_incomplete =
          .different "items" (some ["::Array[::String]", "::Integer"]) none := by decide
      example : assertions_lf = assertions_lifted := by decide
      example : assertions_lf ≠ assertions_crlf := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentLineInventory.report
  puts ARGV == ["--lean"] ? TypeArgumentLineInventory.lean(data) : JSON.pretty_generate(data)
end
