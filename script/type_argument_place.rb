# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "rbs"
require "scarp"
require "tmpdir"

# Two pick(:same) calls are different sites. The selector's byte
# offset is the identity. Extracting one moves that selector and
# shifts the other. One site does not cover both. Exchanging the
# type arguments keeps the Ruby result.
module TypeArgumentPlace
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      def initialize: () -> void
      def events: () -> Array[Symbol]
      def pick: [T] (Symbol, ?Symbol?) -> Symbol
      def use: (Symbol) -> Symbol
      def value: () -> Symbol
    end
  RBS

  CONFIG = <<~RUBY
    target :app do
      signature "sig"
      check "probe.rb"
    end
  RUBY

  BEFORE = <<~RUBY
    class Tray
      def initialize
        @events = []
      end
      def events = @events
      def pick(role, value = nil)
        @events << role
        value || role
      end
      def use(value)
        @events << :used
        value
      end
      def value
        use(
          pick(:same) # $ String
        )
        pick(:same) # $ Symbol
      end
    end
  RUBY

  EXTRACTED = <<~RUBY
    class Tray
      def initialize
        @events = []
      end
      def events = @events
      def pick(role, value = nil)
        @events << role
        value || role
      end
      def use(value)
        @events << :used
        value
      end
      def value
        saved = pick(:same) # $ String
        use(
          saved
        )
        pick(:same) # $ Symbol
      end
    end
  RUBY

  MOVED = 229
  RETAINED = 262
  MOVED_AFTER = 226
  RETAINED_AFTER = 280
  LENGTH = 4

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def each_node(node, &visit)
    return unless node.is_a?(Prism::Node)
    visit.call(node)
    node.compact_child_nodes.each { each_node(_1, &visit) }
  end

  def picks(text)
    parsed = Prism.parse(text)
    raise parsed.errors.inspect unless parsed.success?
    found = []
    each_node(parsed.value) do |node|
      next unless node.is_a?(Prism::CallNode) && node.name == :pick
      label = node.arguments&.arguments&.first
      next unless label.is_a?(Prism::SymbolNode) && label.unescaped == "same"
      found << node
    end
    found.sort_by { _1.message_loc.start_offset }
  end

  def owner_of(calls, comment)
    finished = calls.select { _1.location.end_offset <= comment.fetch(:offset) }
    chosen = finished.max_by { _1.location.end_offset }
    return chosen if chosen && chosen.location.end_line == comment.fetch(:line)
    open = calls.select do |call|
      call.message_loc.start_line == comment.fetch(:line) &&
        call.location.start_offset <= comment.fetch(:offset) &&
        call.location.end_offset > comment.fetch(:offset)
    end
    open.min_by { _1.location.start_offset }
  end

  def applications(text)
    parsed = Prism.parse(text)
    calls = picks(text)
    comments = parsed.comments.filter_map do |comment|
      body = comment.location.slice
      next unless body.match?(/\A#\s*\$\s*/)
      types = body.sub(/\A#\s*\$\s*/, "").split(",").map(&:strip)
      types.each { |type| RBS::Parser.parse_type(type) }
      { offset: comment.location.start_offset, line: comment.location.start_line, types: types }
    end
    owned = {}
    comments.each do |comment|
      call = owner_of(calls, comment) or raise "comment has no call"
      place = call.message_loc.start_offset
      raise "two comments at #{place}" if owned.key?(place)
      owned[place] = comment.fetch(:types)
    end
    raise "places: #{owned.keys.inspect}" unless owned.size == 2
    owned.sort.map { |place, types| [place.to_s, types] }
  end

  def replacement(text, start, stop, content)
    { kept_before: text.byteslice(0...start), removed: text.byteslice(start...stop),
      inserted: content, suffix: text.byteslice(stop..) }
  end

  def written(step)
    step.values_at(:kept_before, :inserted, :suffix).join
  end

  # The same two edits the extract performs: replace the inner call
  # with saved, then insert the assignment above use.
  def edits
    start = MOVED
    stop = BEFORE.b.index("\n", start)
    first = replacement(BEFORE, start, stop, "saved")
    intermediate = written(first)
    insertion = intermediate.b.index("    use(\n")
    second = replacement(intermediate, insertion, insertion, "    saved = #{first.fetch(:removed)}\n")
    raise "extract bytes differ" unless written(second) == EXTRACTED
    { first: first, second: second }
  end

  def transport(edit, first, count)
    kept = edit.fetch(:kept_before).bytesize
    removed = edit.fetch(:removed).bytesize
    before = kept + removed + edit.fetch(:suffix).bytesize
    if first + count <= kept
      first
    elsif kept + removed <= first && first + count <= before
      kept + edit.fetch(:inserted).bytesize + (first - (kept + removed))
    end
  end

  def calls(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), CONFIG)
      out, err, status = Open3.capture3(scarp_bin, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
      raise err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
      data = JSON.parse(out)
      file = data.fetch("files").find { _1["path"] == "probe.rb" } or raise "scarp did not check probe.rb"
      selected = file.fetch("calls").select { _1["method_name"] == "pick" }
      {
        diagnostics: file.fetch("diagnostics").map { _1.fetch("code") }.sort,
        calls: selected.map do |raw|
          {
            decls: raw.fetch("method_decls"), kind: raw.fetch("kind"),
            return_type: raw.fetch("return_type"),
            arguments: (raw["arguments"] || []).map { _1["type"] }
          }
        end
      }
    end
  end

  def runtime(text)
    runner = <<~RUBY
      tray = Tray.new
      puts JSON.generate(value: tray.value, events: tray.events)
    RUBY
    stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
    raise stderr unless status.success?
    JSON.parse(stdout)
  end

  def swapped
    BEFORE.sub("# $ String", "# $ Temporary").sub("# $ Symbol", "# $ String").sub("# $ Temporary", "# $ Symbol")
  end

  def report
    steps = edits
    later = transport(steps.fetch(:first), RETAINED, LENGTH)
    final = transport(steps.fetch(:second), later, LENGTH)
    raise [later, final].inspect unless later == 245 && final == RETAINED_AFTER
    raise "moved selector transported" unless transport(steps.fetch(:first), MOVED, LENGTH).nil?
    sources = { before: BEFORE, extracted: EXTRACTED, swapped: swapped }
    rows = sources.to_h { |name, text| [name, applications(text)] }
    {
      rows: rows,
      steps: steps,
      scarp: sources.to_h { |name, text| [name, calls(text)] },
      ruby: sources.to_h { |name, text| [name, runtime(text)] }
    }
  end

  def lean_rows(rows)
    body = rows.map do |place, types|
      quoted = types.map { |type| "\"#{type}\"" }.join(", ")
      "(\"#{place}\", some [#{quoted}])"
    end
    "[#{body.join(", ")}]"
  end

  def replacement_term(step)
    fields = step.values_at(:kept_before, :removed, :inserted, :suffix).map { "bytes #{_1.to_json}" }
    "⟨#{fields.join(", ")}⟩"
  end

  def lean(data)
    <<~LEAN
      import Rbs.EditTransport
      import Rbs.TypeArgumentPlace

      open Rbs.EditTransport Rbs.TypeArgumentPlace Rbs.TypeArgumentInventory
      set_option maxRecDepth 8192

      def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
      def replaceArgument : Replacement := #{replacement_term(data.fetch(:steps).fetch(:first))}
      def insertLocal : Replacement := #{replacement_term(data.fetch(:steps).fetch(:second))}
      def observed_before : List Row := #{lean_rows(data.dig(:rows, :before))}
      def observed_extracted : List Row := #{lean_rows(data.dig(:rows, :extracted))}
      def observed_swapped : List Row := #{lean_rows(data.dig(:rows, :swapped))}

      example : observed_before = placeRowsBefore := by decide
      example : observed_extracted = placeRowsAfter := by decide
      example : judge placeCallsBefore placeCallsAfter placeLinks observed_before observed_extracted = .preserved := by decide
      example : judge placeCallsBefore placeCallsAfter [(movedBefore, movedAfter)] observed_before observed_extracted = .coverage := by decide
      example : judge placeCallsBefore placeCallsBefore
          [(movedBefore, movedBefore), (retainedBefore, retainedBefore)]
          observed_before observed_swapped =
        .different movedBefore movedBefore (some ["String"]) (some ["Symbol"]) := by decide
      example : transport replaceArgument #{MOVED} #{LENGTH} = none := by decide
      example : transport replaceArgument #{RETAINED} #{LENGTH} = some 245 := by decide
      example : transport insertLocal 245 #{LENGTH} = some #{RETAINED_AFTER} := by decide

      theorem retainedSelector :
          slice (before replaceArgument) #{RETAINED} #{LENGTH} =
          slice (after insertLocal) #{RETAINED_AFTER} #{LENGTH} := by
        have first := transport_preserves_bytes replaceArgument #{RETAINED} #{LENGTH} 245 (by decide)
        have second := transport_preserves_bytes insertLocal 245 #{LENGTH} #{RETAINED_AFTER} (by decide)
        rw [first]
        exact second
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentPlace.report
  puts ARGV == ["--lean"] ? TypeArgumentPlace.lean(data) : JSON.pretty_generate(data.except(:steps))
end
