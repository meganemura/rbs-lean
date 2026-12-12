# frozen_string_literal: true

require_relative "type_argument_owner"

module TypeArgumentLineEndings
  module_function

  def cases
    source = TypeArgumentOwner.versions.first.fetch(:original)
    controls = {
      ordinary: source,
      multibyte: source.sub("ranges.map", '"🍵"; ranges.map'),
      lone_cr: source.sub("  def lines", "  # keep the CR before this text\r.\n  def lines")
    }
    controls.flat_map do |name, text|
      [[:"#{name}_lf", text], [:"#{name}_crlf", text.gsub("\n", "\r\n")]]
    end.to_h
  end

  def raw_boundaries(text)
    chars = text.chars
    positions = [0]
    while positions.last < chars.size
      first = positions.last
      width = chars[first] == "\r" && chars[first + 1] == "\n" ? 2 : 1
      positions << first + width
    end
    positions
  end

  def payload_bounds(comment)
    position = comment.location.expression
    payload = comment.text.delete_prefix("#")
    prefix = comment.text.size - payload.lstrip.size
    suffix = comment.text.size - payload.strip.size - prefix
    [position.begin_pos + prefix, position.end_pos - suffix]
  end

  def projection(text)
    parser_buffer = Parser::Source::Buffer.new("probe.rb", 1, source: text)
    ast, comments = Steep::Source.new_parser.parse_with_comments(parser_buffer)
    type_comment = comments.find { _1.inline? && _1.text.match?(/\A#\s*\$/) } or raise "missing comment"
    position = type_comment.location.expression
    first, last = payload_bounds(type_comment)
    raw_positions = raw_boundaries(text)
    raw_first = raw_positions.fetch(first)
    raw_last = raw_positions.fetch(last)
    rbs_buffer = RBS::Buffer.new(name: "probe.rb", content: text)
    stale = RBS::Location.new(rbs_buffer, first, last)
    lifted = RBS::Location.new(rbs_buffer, raw_first, raw_last)
    application = Steep::AST::Node::TypeApplication.parse(lifted) or raise "lifted comment did not parse"
    restored = Steep::Source.insert_type_node(ast, { application.line => application })
    prism = Prism.parse(text).comments.find { _1.location.slice.match?(/\A#\s*\$/) } or raise "missing Prism comment"
    raw_comment = raw_positions.fetch(position.begin_pos)
    byte = prism.location.start_offset
    raise "different raw comment offset" unless text[0...raw_comment].bytesize == byte
    data = { raw: text, normalized: parser_buffer.source, comment: position.begin_pos,
      byte:, scalar: raw_comment, parser_range: [first, last - first], raw_range: [raw_first, raw_last - raw_first],
      stale: stale.source, lifted: lifted.source }
    [data, restored]
  end

  def observe_source(text, factory)
    data, restored = projection(text)
    data.merge(attached: TypeArgumentOwner.attached(text, "probe.rb", factory),
               restored: TypeArgumentOwner.attached_nodes(restored))
  end

  def observe(text, signature, factory)
    result = observe_source(text, factory)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      trace = BoundCall.trace(dir, text, signature:).transform_values { _1.fetch(:arguments) }
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      result.merge(trace:, tools:, runtime: TypeArgumentOwner.runtime(text))
    end
  end

  def report
    _, signature = TypeArgumentOwner.buffer_fixture
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: environment))
    cases.transform_values { observe(_1, signature, factory) }
  end

  def lean(data)
    lines = ["import Rbs.LineEndings", "open Rbs.LineEndings", "set_option maxRecDepth 4096"]
    data.each do |name, row|
      first, count = row.fetch(:parser_range)
      raw_first, raw_count = row.fetch(:raw_range)
      lines << "def chunks_#{name} : List Chunk := chunks (#{row[:raw].codepoints.inspect}.map Char.ofNat)"
      lines << "example : cooked chunks_#{name} = #{row[:normalized].codepoints.inspect}.map Char.ofNat := by decide"
      lines << "example : lift chunks_#{name} #{first} #{count} = some (#{raw_first}, #{raw_count}) := by decide"
      lines << "example : rawByteOffset chunks_#{name} #{row[:comment]} = #{row[:byte]} := by decide"
      lines << "example : slice (raw chunks_#{name}) #{raw_first} #{raw_count} = #{row[:lifted].codepoints.inspect}.map Char.ofNat := by decide"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentLineEndings.report
  puts ARGV == ["--lean"] ? TypeArgumentLineEndings.lean(data) : JSON.pretty_generate(data)
end
