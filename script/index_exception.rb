# frozen_string_literal: true

require_relative "index_extraction"

module IndexException
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      attr_reader events: Array[Symbol]
      def initialize: () -> void
      def receiver: () -> String
      def offset: () -> Range[Integer]
      def value: () -> String?
    end
  RBS

  SOURCE = <<~'RUBY'
    class Tray
      attr_reader :events
      def initialize
        @events = []
      end

      def receiver
        @events << :receiver
        raise RuntimeError, "missing receiver"
      end

      def offset
        @events << :offset
        0...1
      end

      def value
        RECEIVER[offset()]
      end
    end
  RUBY

  def fixtures
    # Tydy 769f555 refuses the failing receiver variant and writes the literal variant.
    failing = SOURCE.sub("RECEIVER", "receiver()")
    literal = SOURCE.sub("RECEIVER", '"tea"')
    {
      failing: failing,
      forced: failing.sub("    receiver()[offset()]", "    saved = offset()\n    receiver()[saved]"),
      literal: literal,
      extracted: literal.sub('    "tea"[offset()]', "    saved = offset()\n    \"tea\"[saved]")
    }
  end

  def view(text)
    tree = Prism.parse(text).value
    method = tree.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :value }
    nodes = method.body.body
    call = nodes.last
    raise "unsupported indexing expression" unless call.is_a?(Prism::CallNode) && call.name == :[]
    receiver =
      case call.receiver
      when Prism::StringNode then :literal if call.receiver.unescaped == "tea"
      when Prism::CallNode then :failing if call.receiver.name == :receiver && call.receiver.receiver.nil?
      end
    raise "unsupported receiver" unless receiver
    argument = call.arguments.arguments.fetch(0)
    mode =
      case argument
      when Prism::CallNode
        raise "different original evaluation" unless nodes.size == 1 && argument.name == :offset && argument.receiver.nil?
        :original
      when Prism::LocalVariableReadNode
        assignment = nodes.first
        unless nodes.size == 2 && assignment.is_a?(Prism::LocalVariableWriteNode) &&
          assignment.name == argument.name && assignment.value.is_a?(Prism::CallNode) &&
          assignment.value.name == :offset && assignment.value.receiver.nil?
          raise "different extracted evaluation"
        end
        :extracted
      else raise "unsupported indexing argument"
      end
    loc = call.message_loc
    { receiver:, mode:, coordinate: [loc.start_line, loc.start_character_column] }
  end

  def inspect_case(text)
    source = view(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      call = nil
      BoundCall.trace(dir, text, signature: SIGNATURE) do |typing|
        call = IndexOverload.index_call(typing, source.fetch(:coordinate))
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      runner = <<~'RUBY'
        tray = Tray.new
        result =
          begin
            { status: "ok", value: tray.value, events: tray.events }
          rescue => e
            { status: "raised", error: e.class.name, message: e.message, events: tray.events }
          end
        puts JSON.generate(result)
      RUBY
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
      raise stderr unless status.success?
      { source:, call:, tools:, runtime: JSON.parse(stdout) }
    end
  end

  def report
    fixtures.transform_values { inspect_case(_1) }
  end

  def lean_outcome(runtime)
    case runtime.fetch("status")
    when "ok"
      ".ok #{runtime.fetch("value").dump}.toList"
    when "raised"
      error = runtime.fetch("error")
      message = runtime.fetch("message")
      raise "unsupported runtime error: #{error}: #{message}" unless error == "RuntimeError" && message == "missing receiver"
      ".raised .missingReceiver"
    else
      raise "unsupported runtime status: #{runtime.inspect}"
    end
  end

  def lean(data)
    lines = ["import Rbs.IndexException", "import Rbs.IndexOverload", "open Rbs.IndexException Rbs.IndexOverload"]
    data.each do |name, row|
      runtime = row.fetch(:runtime)
      labels = runtime.fetch("events").map { |event| ".#{{ "receiver" => "receiver", "offset" => "offset" }.fetch(event)}" }
      mode, receiver = row.fetch(:source).values_at(:mode, :receiver)
      lines << "def observed_#{name} : Observation := ⟨#{lean_outcome(runtime)}, [#{labels.join(', ')}]⟩"
      lines << "def chosen_#{name} : Option Kind := some .#{row[:call][:selected]}"
      lines << "example : #{mode} .#{receiver} [] = observed_#{name} := by decide"
    end
    lines << <<~LEAN
      example : observed_failing.outcome = observed_forced.outcome := by decide
      example : observed_failing.events ≠ observed_forced.events := by decide
      example : observed_failing ≠ observed_forced := by decide
      example : observed_literal = observed_extracted := by decide
      example : chosen_failing = chosen_forced ∧ result chosen_failing = result chosen_forced := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = IndexException.report
  puts ARGV == ["--lean"] ? IndexException.lean(data) : JSON.pretty_generate(data)
end
