# frozen_string_literal: true

require "json"
require "open3"
require "rbs"
require "scarp"
require "tmpdir"

# extract-local replaces the selector pick with the local saved.
# The type arguments and the Ruby result stay. The selector bytes do not.
module TypeArgumentSpelling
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

  OLD_PLACE = 229
  MOVED_PICK = 226
  USE_SAVED = 264

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def replacement(text, start, stop, content)
    { kept_before: text.byteslice(0...start), removed: text.byteslice(start...stop),
      inserted: content, suffix: text.byteslice(stop..) }
  end

  def written(step)
    step.values_at(:kept_before, :inserted, :suffix).join
  end

  def edits
    stop = BEFORE.b.index("\n", OLD_PLACE)
    first = replacement(BEFORE, OLD_PLACE, stop, "saved")
    intermediate = written(first)
    raise "use site" unless intermediate.byteslice(OLD_PLACE, 5) == "saved"
    raise "old selector" unless BEFORE.byteslice(OLD_PLACE, 4) == "pick"
    insertion = intermediate.b.index("    use(\n")
    second = replacement(intermediate, insertion, insertion, "    saved = #{first.fetch(:removed)}\n")
    final = written(second)
    raise "extract bytes differ" unless final == EXTRACTED
    raise "moved selector" unless final.byteslice(MOVED_PICK, 4) == "pick"
    raise "saved use" unless final.byteslice(USE_SAVED, 5) == "saved"
    { first: first, second: second }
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

  def report
    { steps: edits, before: { scarp: calls(BEFORE), ruby: runtime(BEFORE) },
      extracted: { scarp: calls(EXTRACTED), ruby: runtime(EXTRACTED) } }
  end

  def replacement_term(step)
    fields = step.values_at(:kept_before, :removed, :inserted, :suffix).map { "bytes #{_1.to_json}" }
    "⟨#{fields.join(", ")}⟩"
  end

  def lean(data)
    <<~LEAN
      import Rbs.EditTransport
      import Rbs.TypeArgumentSpelling

      open Rbs.EditTransport Rbs.TypeArgumentSpelling
      set_option maxRecDepth 8192

      def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
      def replaceArgument : Replacement := #{replacement_term(data.fetch(:steps).fetch(:first))}
      def insertLocal : Replacement := #{replacement_term(data.fetch(:steps).fetch(:second))}

      example : slice (before replaceArgument) #{OLD_PLACE} 4 = bytes "pick" := by decide
      example : slice (after replaceArgument) #{OLD_PLACE} 5 = bytes "saved" := by decide
      example : slice (after insertLocal) #{MOVED_PICK} 4 = bytes "pick" := by decide
      example : slice (after insertLocal) #{USE_SAVED} 5 = bytes "saved" := by decide
      example : judge (bytes "pick") (bytes "saved") (some ["String"]) (some ["String"]) = .spelling := by decide
      example : judge (bytes "pick") (bytes "pick") (some ["String"]) (some ["String"]) = .preserved := by decide
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentSpelling.report
  puts ARGV == ["--lean"] ? TypeArgumentSpelling.lean(data) : JSON.pretty_generate(data.except(:steps))
end
