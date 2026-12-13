# frozen_string_literal: true

require "json"
require "open3"
require "scarp"
require "tmpdir"

# Scarp's argument type for pick(:same) is the role ::Symbol.
# The comment says String. The role value is same and the return
# stays ::Symbol.
module TypeArgumentArgument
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

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def comments(text)
    text.lines.filter_map do |line|
      match = line.match(/#\s*\$\s*(\S+)/)
      match[1] if match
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
    { before: BEFORE, extracted: EXTRACTED }.to_h do |name, text|
      [name, { comments: comments(text), scarp: calls(text), ruby: runtime(text) }]
    end
  end

  def lean(data)
    row = data.fetch(:extracted)
    comment = row.fetch(:comments).fetch(0)
    call = row.dig(:scarp, :calls).fetch(0)
    argument = call.fetch(:arguments).fetch(0)
    returned = call.fetch(:return_type)
    role = row.dig(:ruby, "value")
    <<~LEAN
      import Rbs.TypeArgumentArgument
      open Rbs.TypeArgumentArgument
      def observedComment : String := #{comment.to_json}
      def observedArgument : String := #{argument.to_json}
      def observedReturn : String := #{returned.to_json}
      def observedRole : String := #{role.to_json}
      example : observedComment = commentText ∧ observedArgument = argumentType ∧
        observedReturn = returnType ∧ observedRole = roleValue := by decide
      example : judge observedComment observedArgument observedReturn observedRole
          observedComment observedArgument observedReturn observedRole = .kept := by decide
      example : judge observedComment observedArgument observedReturn observedRole
          observedComment observedComment observedReturn observedRole = .argument := by decide
      example : judge observedComment observedArgument observedReturn observedRole
          observedArgument observedArgument observedReturn observedRole = .comment := by decide
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  puts ARGV == ["--lean"] ? TypeArgumentArgument.lean(TypeArgumentArgument.report) : JSON.pretty_generate(TypeArgumentArgument.report)
end
