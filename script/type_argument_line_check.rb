# frozen_string_literal: true

require_relative "type_argument_line_endings"

module TypeArgumentLineCheck
  module_function

  CASES = %i[start start_bad close outer].freeze

  # Rebuild the selected annotation on a fixture with no other
  # mappings. Keep the original RBS buffer and source bytes.
  def restore(source)
    unless source.mapping.values.flatten.empty? && source.comments.size == 1
      raise "additional source annotations are unsupported"
    end
    _, node = TypeArgumentLineEndings.projection(source.buffer.content)
    Steep::Source.new(buffer: source.buffer, path: source.path, node:, mapping: source.mapping,
                      comments: source.comments, ignores: source.ignores)
  end

  def diagnostics(typing)
    typing.errors.map do |error|
      loc = error.location
      line, column = loc.is_a?(RBS::Location) ? [loc.start_line, loc.start_column] : [loc.line, loc.column]
      [line, column, error.diagnostic_code]
    end.sort
  end

  def inspect_call(source, signature, corrected:)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), source)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      applications = errors = nil
      project_source = corrected ? method(:restore) : nil
      raw_trace = BoundCall.trace(dir, source, signature:, project_source:) do |typing|
        raise "changed raw source" unless typing.source.buffer.content == source
        applications = TypeArgumentOwner.attached_nodes(typing.source.node)
        errors = diagnostics(typing)
      end
      keys = applications.map { _1.fetch(:comment) }
      raise "trace has no unique attached call" unless keys == keys.uniq && (raw_trace.keys - keys).empty?
      trace = applications.filter_map do |site|
        arguments = raw_trace[site.fetch(:comment)]&.fetch(:arguments)
        [site.fetch(:name), arguments] if arguments
      end
      { attached: applications.map { _1.fetch(:name) }, trace:, errors: }
    end
  end

  def report
    sources, signature = TypeArgumentOwner.versions
    CASES.to_h do |name|
      lf = sources.fetch(name)
      crlf = lf.gsub("\n", "\r\n")
      [name, { lf: inspect_call(lf, signature, corrected: false),
               crlf: inspect_call(crlf, signature, corrected: false),
               lifted: inspect_call(crlf, signature, corrected: true),
               runtime: [lf, crlf].map { TypeArgumentOwner.runtime(_1) } }]
    end
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentPairs", "open Rbs.TypeArgumentPairs"]
    data.each do |name, rows|
      rows.slice(:lf, :crlf, :lifted).each do |variant, row|
        label = "#{name}_#{variant}"
        trace = row[:trace].map { |site, arguments| "(#{site.dump}, #{arguments.inspect})" }
        diagnostics = row[:errors].map { |line, column, code| "(#{line}, #{column}, #{code.dump})" }
        lines << "def args_#{label} : Entries := [#{trace.join(', ')}]"
        lines << "def attached_#{label} : List String := #{row[:attached].inspect}"
        lines << "def diagnostics_#{label} : List (Nat × Nat × String) := [#{diagnostics.join(', ')}]"
      end
      lines << "example : compare args_#{name}_lf args_#{name}_lifted = .preserved := by decide"
      lines << "example : attached_#{name}_lf = attached_#{name}_lifted := by decide"
      lines << "example : diagnostics_#{name}_lf = diagnostics_#{name}_lifted := by decide"
    end
    lines << <<~LEAN
      example : compare args_start_lf args_start_crlf =
          .different "map" (some ["::String"]) none := by decide
      example : diagnostics_start_bad_lf ≠ diagnostics_start_bad_crlf := by decide
      example : compare args_close_lf args_close_crlf = .preserved := by decide
      example : compare args_outer_lf args_outer_crlf =
          .different "keep" (some ["::String"]) none := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentLineCheck.report
  puts ARGV == ["--lean"] ? TypeArgumentLineCheck.lean(data) : JSON.pretty_generate(data)
end
