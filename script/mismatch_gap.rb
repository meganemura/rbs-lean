# frozen_string_literal: true

# A blank line after def pick and before the call leaves the body
# mismatch on line 6 and moves the call. The role value stays :same.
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

def source(comment, gap)
  lines = [
    "class Tray",
    "  attr_reader :events",
    "  def initialize",
    "    @events = []",
    "  end",
    "  def pick(role)",
    "    @events << role",
    "    role",
    "  end"
  ]
  lines << "" if gap
  lines << "  def value"
  lines << "    pick(:same) # $ #{comment}"
  lines << "  end"
  lines << "end"
  lines.join("\n") + "\n"
end

def observe(text)
  shop = Module.new
  shop.module_eval(text)
  tray = shop::Tray.new
  { "value" => tray.value, "events" => tray.events.dup }
end

def scarp(text)
  Dir.mktmpdir("mismatch-gap") do |dir|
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
      "line" => diag.dig("start", "line"),
      "start" => diag.dig("start", "column"),
      "end" => diag.dig("end", "column"),
      "return" => call.fetch("return_type"),
      "call_line" => call.dig("start", "line"),
      "call_start" => call.dig("start", "column"),
      "call_end" => call.dig("end", "column")
    }
  end
end

def lean(row)
  <<~LEAN
    import Rbs.MismatchGap
    namespace MismatchGapReplay
    open Rbs.MismatchGap
    def measuredLine : Nat := #{row.fetch("line")}
    def measuredCall : Nat := #{row.fetch("call_line")}
    example : measuredLine = diagnosticLine := by decide
    example : measuredCall = callAfter := by decide
    example : judge measuredLine movedLine "same" "same" = .moved := by decide
    end MismatchGapReplay
  LEAN
end

reports = {}
{ false => [6, 11], true => [6, 12] }.each do |gap, (line, call_line)|
  %w[String Symbol].each do |comment|
    text = source(comment, gap)
    abort observe(text).inspect unless observe(text) == { "value" => :same, "events" => [:same] }
    report = scarp(text)
    abort report.inspect unless report.fetch("code") == "Ruby::MethodBodyTypeMismatch" &&
      report.fetch("line") == line &&
      report.fetch("start") == 6 && report.fetch("end") == 10 &&
      report.fetch("call_line") == call_line &&
      report.fetch("call_start") == 4 && report.fetch("call_end") == 15 &&
      report.fetch("return") == "::#{comment}"
    reports[[gap, comment]] = report
  end
end

File.write(ARGV.fetch(0), lean(reports[[true, "String"]]))
