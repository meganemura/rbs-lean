# frozen_string_literal: true

require "json"
require "open3"
require "scarp"
require "tmpdir"

# [T] (Symbol) -> T instantiates the return from the comment.
# String prints ::String and Symbol prints ::Symbol. The body is
# checked against T, so both comments are MethodBodyTypeMismatch.
# The role value stays same.
module TypeArgumentInstantiation
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      def initialize: () -> void
      def events: () -> Array[Symbol]
      def pick: [T] (Symbol) -> T
      def value: () -> untyped
    end
  RBS

  CONFIG = <<~RUBY
    target :app do
      signature "sig"
      check "probe.rb"
    end
  RUBY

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

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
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
        diagnostics: file.fetch("diagnostics").map { |diag| { code: diag.fetch("code"), message: diag.fetch("message") } },
        calls: selected.map do |raw|
          {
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
    %w[String Symbol].to_h do |comment|
      text = source(comment)
      [comment, { scarp: calls(text), ruby: runtime(text) }]
    end
  end

  def lean(data)
    string_return = data.dig("String", :scarp, :calls).fetch(0).fetch(:return_type)
    symbol_return = data.dig("Symbol", :scarp, :calls).fetch(0).fetch(:return_type)
    role = data.dig("String", :ruby).fetch("value")
    <<~LEAN
      import Rbs.TypeArgumentInstantiation
      open Rbs.TypeArgumentInstantiation
      def observedString : String := #{string_return.to_json}
      def observedSymbol : String := #{symbol_return.to_json}
      def observedRole : String := #{role.to_json}
      example : observedString = stringReturn ∧ observedSymbol = symbolReturn ∧ observedRole = roleValue := by decide
      example : judge observedString observedRole observedSymbol observedRole = .returned := by decide
      example : judge observedSymbol observedRole observedString observedRole = .returned := by decide
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  puts ARGV == ["--lean"] ? TypeArgumentInstantiation.lean(TypeArgumentInstantiation.report) : JSON.pretty_generate(TypeArgumentInstantiation.report)
end
