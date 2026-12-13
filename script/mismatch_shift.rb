# frozen_string_literal: true

# A blank line above def pick moves the body mismatch down by one
# line. The printed return still follows the comment. The role stays :same.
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

def source(comment, blank)
  body = []
  body << "class Tray"
  body << "  attr_reader :events"
  body << "  def initialize"
  body << "    @events = []"
  body << "  end"
  body << "" if blank
  body << "  def pick(role)"
  body << "    @events << role"
  body << "    role"
  body << "  end"
  body << "  def value"
  body << "    pick(:same) # $ #{comment}"
  body << "  end"
  body << "end"
  body.join("\n") + "\n"
end

def slice(text, line, start_column, end_column)
  text.lines.fetch(line - 1).byteslice(start_column, end_column - start_column)
end

def observe(text)
  shop = Module.new
  shop.module_eval(text)
  tray = shop::Tray.new
  { "value" => tray.value, "events" => tray.events.dup }
end

def scarp(text)
  Dir.mktmpdir("mismatch-shift") do |dir|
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

def lean(plain, shifted)
  <<~LEAN
    import Rbs.MismatchShift
    namespace MismatchShiftReplay
    open Rbs.MismatchShift
    def measuredBefore : Nat := #{plain.fetch("line")}
    def measuredAfter : Nat := #{shifted.fetch("line")}
    def measuredCallBefore : Nat := #{plain.fetch("call_line")}
    def measuredCallAfter : Nat := #{shifted.fetch("call_line")}
    example : measuredBefore = before.line := by decide
    example : measuredAfter = after.line := by decide
    example : measuredCallBefore = callBefore := by decide
    example : measuredCallAfter = callAfter := by decide
    example : judge measuredBefore measuredAfter "::String" "::String" "same" "same" = .kept := by decide
    example : judge measuredBefore measuredBefore "::String" "::String" "same" "same" = .stale := by decide
    end MismatchShiftReplay
  LEAN
end

reports = {}
{ false => 6, true => 7 }.each do |blank, line|
  %w[String Symbol].each do |comment|
    text = source(comment, blank)
    abort observe(text).inspect unless observe(text) == { "value" => :same, "events" => [:same] }
    abort slice(text, line, 6, 10).inspect unless slice(text, line, 6, 10) == "pick"
    report = scarp(text)
    abort report.inspect unless report.fetch("code") == "Ruby::MethodBodyTypeMismatch" &&
      report.fetch("line") == line &&
      report.fetch("start") == 6 && report.fetch("end") == 10 &&
      report.fetch("call_line") == line + 5 &&
      report.fetch("call_start") == 4 && report.fetch("call_end") == 15 &&
      report.fetch("return") == "::#{comment}"
    reports[[blank, comment]] = report
  end
end

plain = reports[[false, "String"]]
shifted = reports[[true, "String"]]
abort reports.inspect unless reports[[false, "Symbol"]].fetch("line") == plain.fetch("line") &&
  reports[[true, "Symbol"]].fetch("line") == shifted.fetch("line")
File.write(ARGV.fetch(0), lean(plain, shifted))
