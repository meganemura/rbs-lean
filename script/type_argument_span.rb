# frozen_string_literal: true

require_relative "type_arguments"

module TypeArgumentSpan
  module_function

  EXTRA = [
    ['("🍀,"), String', "🍀,"],
    ['"🍀,", String', "🍀,"],
    ["((Integer) | String), String", 1],
    ["Hash[(Integer), String], String", { 1 => "k" }]
  ].freeze

  # Use the full list only to recover the boundaries. Reparse each
  # component in the original buffer before resolving names in context.
  def components(loc, variables, newline: true)
    # A trailing RBS comment can consume a closing bracket on its own line
    # of input. Place the synthetic suffix on the following line.
    suffix = newline ? "\n]" : "]"
    tuple = RBS::Parser.parse_type("[#{loc.source}#{suffix}", variables:, require_eof: true)
    return unless tuple.is_a?(RBS::Types::Tuple) && !tuple.types.empty?
    tuple.types.map do |type|
      range = type.location.range
      first = loc.start_pos + range.begin - 1
      stop = loc.start_pos + range.end - 1
      return unless loc.start_pos <= first && first < stop && stop <= loc.end_pos
      raw = RBS::Parser.parse_type(loc.buffer, range: first...stop, variables:, require_eof: true)
      return unless raw == type && raw.location.range == (first...stop) &&
        raw.location.source == type.location.source
      raw
    end
  rescue RBS::ParsingError
    nil
  end

  # Applied only in a child process. Complete all checks before yielding
  # anything so the original parser can handle unsupported syntax.
  module Grouped
    def each_rbs_type(context, subtyping, type_vars)
      types = TypeArgumentSpan.components(type_location, type_vars) or return super
      resolver = RBS::Resolver::TypeNameResolver.build(subtyping.factory.env)
      types.each do |type|
        yield type.map_type_name { |name| resolver.resolve(name, context:) || name.absolute! }
      end
    end
  end

  def rows
    TypeArguments.calls(TypeArguments::INPUTS + EXTRA)
  end

  # Keep syntax edge cases separate from calls with two parsed slots.
  GRAMMAR = ["(Integer), String # extra", "(Integer), String,", "Integer String",
             "Integer,,String", "(Integer, String", "Integer, String,", "Integer, String # extra",
             '("#,"), String # note', 'String # note, Integer'].freeze

  def grammar(dir)
    text = GRAMMAR.map { |t| %(Hash.try_convert({1 => "s"}) # $ #{t}\n) }.join
    arguments = BoundCall.trace(dir, text, signature: "")
    GRAMMAR.each_with_index.map do |source, i|
      buf = RBS::Buffer.new(name: "annotation", content: source)
      loc = RBS::Location.new(buf, 0, source.size)
      parsed = components(loc, [])
      same_line = components(loc, [], newline: false)
      { source:, tuple: parsed&.map(&:to_s), same_line: same_line&.map(&:to_s),
        arguments: arguments.dig(i + 1, :arguments) }
    end
  end

  def worker(grouped)
    require "steep"
    Steep::AST::Node::TypeApplication.prepend(Grouped) if grouped
    text = rows.map { _1[:source] }.join
    Dir.mktmpdir do |dir|
      wrong = TypeArguments.observe(dir, text)
      right = TypeArguments.observe(dir, text.gsub(".bit_length", ".upcase"))
      { wrong:, right:, grammar: grammar(dir) }
    end
  end

  def report
    workers = [:installed, :grouped].to_h do |mode|
      out, err, status = Open3.capture3(Gem.ruby, File.expand_path(__FILE__), "--worker", mode.to_s)
      raise err unless status.success?
      [mode, JSON.parse(out)]
    end
    { rows:, workers:, runtime: TypeArguments.runtime(rows) }
  end

  # Independent Ruby checks tie the observed buffer origins and slices
  # to the entire client file. Lean checks projection of both endpoints.
  def lean(data)
    lines = ["import Rbs.TypeArgumentSpan", "open Rbs.TypeArgumentSpan"]
    data[:workers][:grouped].slice("wrong", "right").each do |kind, report|
      text = data[:rows].map { _1[:source] }.join
      text = text.gsub(".bit_length", ".upcase") if kind == "right"
      data[:rows].each do |row|
        annotation = row[:text] or next
        parsed = report.fetch("parsed").fetch(row[:line].to_s)
        origin = parsed.fetch("origin")
        items = parsed.fetch("items")
        raise "different annotation" unless text[origin, annotation.length] == annotation &&
          parsed["text"] == annotation && text[0...origin].count("\n") + 1 == row[:line]
        raise "missing type" unless items.size == row[:slots].size
        row[:slots].zip(items).each do |slot, item|
          a, b = slot[:span].map { _1 + 1 }
          first, stop = item.fetch("span").map { _1 + origin }
          raise "wrong source" unless text[first...stop] == slot[:source] && item["source"] == slot[:source]
          wrapped = JSON.generate("[#{annotation}\n]")
          lines << "example : slice #{wrapped}.toList #{a} #{b} = #{JSON.generate(item["source"])}.toList := by decide +kernel"
          lines << "example : 1 ≤ #{a} ∧ #{a} ≤ #{b} ∧ #{b} ≤ #{annotation.length} + 1 ∧ " \
                   "project #{origin} #{a} = #{first} ∧ project #{origin} #{b} = #{stop} := by decide +kernel"
        end
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV.first == "--worker"
    puts JSON.generate(TypeArgumentSpan.worker(ARGV.fetch(1) == "grouped"))
  else
    data = TypeArgumentSpan.report
    puts ARGV == ["--lean"] ? TypeArgumentSpan.lean(data) : JSON.pretty_generate(data)
  end
end
