# frozen_string_literal: true

# The body mismatch sits on the method name in def pick.
# The call is a different span. Both comments keep the role :same.
require "json"
require "open3"
require "tmpdir"
require "fileutils"

CHECKOUT = "/agent/repos/scarp/target/debug/scarp"

SIGNATURE = <<~RBS.freeze
  class Tray
    @events: Array[Symbol]
    def initialize: () -> void
    def events: () -> Array[Symbol]
    def pick: [T] (Symbol) -> T
    def value: () -> untyped
  end
RBS

DEFINITION = { "line" => 6, "start" => 6, "end" => 10 }.freeze
CALL = { "line" => 11, "start" => 4, "end" => 15 }.freeze

def source(comment)
  <<~RUBY
    class Tray
      attr_reader :events
      def initialize
        @events = []
      end
      def pick(role)
        @events << role
        role
      end
      def value
        pick(:same) # $ #{comment}
      end
    end
  RUBY
end

def slice(text, place)
  line = text.lines.fetch(place.fetch("line") - 1)
  line.byteslice(place.fetch("start"), place.fetch("end") - place.fetch("start"))
end

def observe(text)
  shop = Module.new
  shop.module_eval(text)
  tray = shop::Tray.new
  { "value" => tray.value, "events" => tray.events.dup }
end

def scarp(text)
  Dir.mktmpdir("mismatch-place") do |dir|
    FileUtils.mkdir_p(File.join(dir, "sig"))
    File.write(File.join(dir, "sig/tray.rbs"), SIGNATURE)
    File.write(File.join(dir, "probe.rb"), text)
    File.write(File.join(dir, "Steepfile"), "target :app do\n  signature \"sig\"\n  check \"probe.rb\"\nend\n")
    out, err, status = Open3.capture3(CHECKOUT, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
    abort err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
    file = JSON.parse(out).fetch("files").find { _1["path"] == "probe.rb" }
    diag = file.fetch("diagnostics").fetch(0)
    call = file.fetch("calls").find { _1["method_name"] == "pick" }
    {
      "code" => diag.fetch("code"),
      "method" => diag.dig("context", "method_name"),
      "diagnostic" => {
        "line" => diag.dig("start", "line"),
        "start" => diag.dig("start", "column"),
        "end" => diag.dig("end", "column")
      },
      "return" => call.fetch("return_type"),
      "call" => {
        "line" => call.dig("start", "line"),
        "start" => call.dig("start", "column"),
        "end" => call.dig("end", "column")
      }
    }
  end
end

def lean_place(name, place)
  "def #{name} : Place := ⟨#{place.fetch("line")}, #{place.fetch("start")}, #{place.fetch("end")}⟩"
end

def lean(row)
  <<~LEAN
    import Rbs.MismatchPlace
    namespace MismatchPlaceReplay
    open Rbs.MismatchPlace
    #{lean_place("measuredDefinition", row.fetch("diagnostic"))}
    #{lean_place("measuredCall", row.fetch("call"))}
    example : measuredDefinition = definitionPlace := by decide
    example : measuredCall = callPlace := by decide
    example : judge measuredDefinition measuredCall "same" "same" = .elsewhere := by decide
    end MismatchPlaceReplay
  LEAN
end

rows = %w[String Symbol].map do |comment|
  text = source(comment)
  abort observe(text).inspect unless observe(text) == { "value" => :same, "events" => [:same] }
  abort slice(text, DEFINITION).inspect unless slice(text, DEFINITION) == "pick"
  abort slice(text, CALL).inspect unless slice(text, CALL) == "pick(:same)"
  report = scarp(text)
  abort report.inspect unless report.fetch("code") == "Ruby::MethodBodyTypeMismatch" &&
    report.fetch("method") == "pick" &&
    report.fetch("diagnostic") == DEFINITION &&
    report.fetch("call") == CALL &&
    report.fetch("return") == "::#{comment}"
  report
end

abort rows.inspect unless rows.map { _1.fetch("diagnostic") }.uniq.size == 1
File.write(ARGV.fetch(0), lean(rows.fetch(0)))
