# frozen_string_literal: true

require_relative "bound_call"

module TypeArguments
  module_function

  INPUTS = [
    [nil, 1],
    ["Integer, String", 1],
    ["(Integer), String", 1],
    ["((Integer)), String", 1],
    ["Integer, (String)", 1],
    ["(Integer)?, String", 1],
    ["Array[(Integer)], String", [1]],
    ["(Array[Integer]), String", [1]],
    ["Hash[Integer, String], String", { 1 => "k" }],
    ["(Hash[Integer, String]), String", { 1 => "k" }]
  ].freeze

  # Parse a complete tuple, using the RBS parser's own nested argument
  # boundaries. Strip the one-character wrapper from reported offsets.
  def slots(text, expected_size: 2)
    tuple = RBS::Parser.parse_type("[#{text}]", require_eof: true)
    raise "unexpected type argument list" unless tuple.is_a?(RBS::Types::Tuple) &&
      (!expected_size || tuple.types.size == expected_size)
    tuple.types.map do |type|
      loc = type.location
      start = loc.start_pos - 1
      stop = loc.end_pos - 1
      raise "bad range" unless text[start...stop] == loc.source
      { type: type.to_s, span: [start, stop], source: loc.source, comma: text[stop..].match?(/\A\s*,/) }
    end
  end

  def calls(inputs = INPUTS)
    inputs.map.with_index do |(text, key), i|
      annotation = text ? " # $ #{text}" : ""
      source = <<~CLIENT
        h#{i} = Hash.try_convert({#{key.inspect} => "s"})#{annotation}
        h#{i}.fetch(#{key.inspect}).bit_length
      CLIENT
      { line: 2 * i + 1, text:, slots: text && slots(text), source: }
    end
  end

  # Inspect every evaluation of the annotation independently of the
  # argument list subsequently consumed by try_method_type.
  def observe(dir, text)
    require "steep"
    parsed = {}
    method = Steep::AST::Node::TypeApplication.instance_method(:types)
    probe = TracePoint.new(:return) do |event|
      application = event.self
      loc = application.type_location
      raise "different source" unless loc.buffer.content == text
      items = event.return_value.map do |item|
        raise "different buffer" unless item.location.buffer.equal?(loc.buffer)
        span = [item.location.start_pos - loc.start_pos, item.location.end_pos - loc.start_pos]
        { type: item.value.to_s, span:, source: item.location.source }
      end
      observation = { text: loc.source, origin: loc.start_pos, items: }
      previous = parsed[application.line] ||= observation
      raise "inconsistent annotation" unless previous == observation
    end
    types = errors = nil
    trace = probe.enable(target: method) do
      BoundCall.trace(dir, text, signature: "") do |typing|
        errors = typing.errors.map do |d|
          loc = d.location
          [loc.respond_to?(:start_line) ? loc.start_line : loc.line, d.diagnostic_code]
        end.sort
        types = typing.source.node.children.each_slice(2).map do |assignment, consumer|
          node = assignment.children.last
          call = typing.call_of(node: node.type == :tapp ? node.children.first : node)
          decls = call.method_decls.to_a
          raise "ambiguous call" unless decls.size == 1
          decl = decls.first
          { owner: decl.method_name.to_s, declaration: decl.method_type.to_s,
            selected: call.actual_method_type.to_s, result: typing.type_of(node: assignment).to_s,
            fetched: typing.type_of(node: consumer.children.first).to_s }
        end
      end
    end
    { parsed:, trace:, types:, errors: }
  end

  def runtime(rows = calls)
    program = +"require 'json'\n"
    rows.each do |row|
      program << <<~DRIVER
        begin
        #{row[:source]}
          raise "expected bit_length to fail"
        rescue NoMethodError => e
          puts JSON.generate([e.name, e.receiver])
        end
      DRIVER
    end
    out, err, status = Open3.capture3(Gem.ruby, "-e", program)
    raise err unless status.success?
    out.lines.map { JSON.parse(_1) }
  end

  def report
    rows = calls
    text = rows.map { _1[:source] }.join
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      File.write("#{dir}/Steepfile", BoundCall::CONFIG)
      File.write("#{dir}/probe.rb", text)
      tools = [:steep, :scarp].to_h do |checker|
        [checker, { default: BoundCall.diagnostics(dir, checker, false),
                    hints: BoundCall.diagnostics(dir, checker, true) }]
      end
      { rows:, tools:, runtime:, **observe(dir, text) }
    end
  end

  # These are the concrete normalized types of this corpus. Require
  # the raw RBS span, spelling and resolved type to agree on each item.
  def resolved(type)
    return "(::Integer | nil)" if type == "Integer?"
    type.gsub(/\w+/) { "::#{_1}" }
  end

  def lean(data)
    lines = ["import Rbs.TypeArguments", "open Rbs.TypeArguments"]
    data[:rows].each do |row|
      next unless row[:text]
      parsed = data[:parsed].fetch(row[:line])
      raise "source changed" unless parsed[:text] == row[:text]
      parsed[:items].each_with_index do |item, i|
        slot = row[:slots].fetch(i)
        raise "unexpected type or span" unless item == slot.slice(:source, :span).merge(type: resolved(slot[:type]))
      end
      slots = row[:slots].map { |s| "⟨#{resolved(s[:type]).dump}, #{s[:comma]}⟩" }
      observed = data[:trace].fetch(row[:line]).fetch(:arguments)
      raise "arguments changed" unless observed == parsed[:items].map { _1[:type] }
      lines << "example : read [#{slots.join(', ')}] = #{observed.inspect} := by rfl"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArguments.report
  puts ARGV == ["--lean"] ? TypeArguments.lean(data) : JSON.pretty_generate(data)
end
