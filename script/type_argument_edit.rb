# frozen_string_literal: true

require_relative "type_argument_owner"
require_relative "type_argument_pairs"

module TypeArgumentEdit
  module_function

  # Observe both the selector on ranges and any same-spelling selector.
  # No predicted byte position is passed to Prism.
  def selectors(source)
    rows = []
    visit = lambda do |node|
      if node.is_a?(Prism::CallNode) && %i[map collect].include?(node.name)
        loc = node.message_loc or raise "missing selector"
        rows << { method: node.name, on_ranges: node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :ranges,
                  first: loc.start_offset, count: loc.length,
                  coordinate: [loc.start_line, loc.start_character_column] }
      end
      node.compact_child_nodes.each(&visit)
    end
    visit.call(Prism.parse(source).value)
    rows
  end

  def select_range_call(source)
    targets = selectors(source).select { _1[:on_ranges] }
    raise "expected one call on ranges" unless targets.size == 1
    targets.first
  end

  def edit(source, first, stop, inserted)
    { kept_before: source.byteslice(0...first), removed: source.byteslice(first...stop),
      inserted:, suffix: source.byteslice(stop..) }
  end

  def edits(source, target)
    first = target.fetch(:first)
    stop = first + target.fetch(:count)
    line_end = source.b.index("\n", stop)
    line_start = source.b.rindex("\n", first) + 1
    raise "unrecognized Buffer#lines source" unless source.byteslice(stop...line_end).include?('#$ String')
    prefix = "      [0].map { _1 } # 🍵\n"
    { opening: edit(source, stop, line_end, TypeArgumentOwner.replacement(:start).delete_prefix("ranges.map")),
      closing: edit(source, stop, line_end, TypeArgumentOwner.replacement(:close).delete_prefix("ranges.map")),
      shifted: edit(source, line_start, line_start, prefix),
      overwritten: edit(source, first, stop, "collect") }
  end

  def observe(text, signature, factory, site, label: "ranges_call")
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      paired = TypeArgumentPairs.observe(dir, text, signature, factory, ids: { site.fetch(:coordinate) => label })
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      paired.merge(tools:, runtime: TypeArgumentOwner.runtime(text))
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: environment))
    versions, signature = TypeArgumentOwner.versions
    baseline = versions.fetch(:original)
    original = select_range_call(baseline)
    rows = edits(baseline, original).each_with_object({}) do |(name, chunks), result|
      raise "incorrect replacement description" unless chunks.values_at(:kept_before, :removed, :suffix).join == baseline
      edited = chunks.values_at(:kept_before, :inserted, :suffix).join
      target = select_range_call(edited)
      label = name == :overwritten ? "edited_only" : "ranges_call"
      result[name] = observe(edited, signature, factory, target, label:).merge(
        chunks:, target:, selectors: selectors(edited)
      )
    end
    rows.merge(baseline: observe(baseline, signature, factory, original).merge(target: original))
  end

  def lean(data)
    lines = ["import Rbs.EditTransport", "import Rbs.TypeArgumentPairs",
             "open Rbs.EditTransport Rbs.TypeArgumentPairs", "set_option maxRecDepth 4096"]
    data.each do |name, row|
      pair = row[:sites].map { |site| "(#{site[:site].dump}, #{site[:expanded].inspect})" }
      lines << "def types_#{name} : Entries := [#{pair.join(', ')}]" unless name == :overwritten
      chunks = row[:chunks] or next
      parts = chunks.values_at(:kept_before, :removed, :inserted, :suffix).map { _1.bytes.inspect }
      lines << "def edit_#{name} : Replacement := ⟨#{parts.join(', ')}⟩"
      lines << "def site_#{name} : Nat := #{row[:target][:first]}" unless name == :overwritten
    end
    first, count = data[:baseline][:target].values_at(:first, :count)
    lines << <<~LEAN
      example : transport edit_opening #{first} #{count} = some site_opening := by decide
      example : transport edit_closing #{first} #{count} = some site_closing := by decide
      example : transport edit_shifted #{first} #{count} = some site_shifted := by decide
      example : transport edit_overwritten #{first} #{count} = none := by decide
      example : compare types_baseline types_opening = .preserved := by decide
      example : compare types_baseline types_closing =
          .different "ranges_call" (some ["::String"]) none := by decide
      example : compare types_baseline types_shifted = .preserved := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentEdit.report
  puts ARGV == ["--lean"] ? TypeArgumentEdit.lean(data) : JSON.pretty_generate(data)
end
