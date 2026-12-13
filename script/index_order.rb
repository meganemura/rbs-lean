# frozen_string_literal: true

require_relative "index_extraction"

module IndexOrder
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
        "tea"
      end

      def offset
        stop = @events.include?(:receiver) ? 2 : 1
        @events << :offset
        0...stop
      end

      def value
        RECEIVER[offset()]
      end
    end
  RUBY

  def fixtures
    # Tydy e6d4bb2 refuses the effectful variant and writes the literal variant.
    effectful = SOURCE.sub("RECEIVER", "receiver()")
    literal = SOURCE.sub("RECEIVER", '"tea"')
    {
      effectful: effectful,
      forced: effectful.sub("    receiver()[offset()]", "    saved = offset()\n    receiver()[saved]"),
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
      when Prism::CallNode then :recorded if call.receiver.name == :receiver && call.receiver.receiver.nil?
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
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e",
        text + "\ntray = Tray.new\nputs JSON.generate([tray.value, tray.events])\n")
      raise stderr unless status.success?
      { source:, call:, tools:, runtime: JSON.parse(stdout) }
    end
  end

  def report
    fixtures.transform_values { inspect_case(_1) }
  end

  def lean(data)
    lines = ["import Rbs.IndexOrder", "import Rbs.IndexOverload", "open Rbs.IndexOrder Rbs.IndexOverload"]
    data.each do |name, row|
      text, events = row.fetch(:runtime)
      labels = events.map { |event| ".#{{ "receiver" => "receiver", "offset" => "offset" }.fetch(event)}" }
      mode, receiver = row.fetch(:source).values_at(:mode, :receiver)
      lines << "def observed_#{name} : Observation := ⟨#{text.dump}.toList, [#{labels.join(', ')}]⟩"
      lines << "def chosen_#{name} : Option Kind := some .#{row[:call][:selected]}"
      lines << "example : #{mode} .#{receiver} [] = observed_#{name} := by decide"
    end
    lines << <<~LEAN
      example : observed_effectful ≠ observed_forced := by decide
      example : observed_literal = observed_extracted := by decide
      example : chosen_effectful = chosen_forced ∧ result chosen_effectful = result chosen_forced := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = IndexOrder.report
  puts ARGV == ["--lean"] ? IndexOrder.lean(data) : JSON.pretty_generate(data)
end
