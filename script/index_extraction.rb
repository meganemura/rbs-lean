# frozen_string_literal: true

require_relative "index_overload"

module IndexExtraction
  module_function

  SIGNATURE = <<~RBS
    class Tray
      def value: () -> String?
    end
  RBS

  # Original and written files from Tydy e6d4bb2.
  BEFORE = <<~'RUBY'
    class Tray
      def value
        "tea"[0...2]
      end
    end
  RUBY

  EXTRACTED = <<~'RUBY'
    class Tray
      def value
        index = 0...2
        "tea"[index]
      end
    end
  RUBY

  def syntax(text)
    root = Prism.parse(text).value
    method = root.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :value }
    nodes = method.body.body
    call = nodes.last
    raise "unsupported value body" unless call.is_a?(Prism::CallNode) && call.name == :[] &&
      call.receiver.is_a?(Prism::StringNode) && call.receiver.unescaped == "tea" &&
      call.opening_loc&.slice == "[" && call.closing_loc&.slice == "]"
    argument = call.arguments.arguments.fetch(0)
    if nodes.size == 1
      initializer = argument
    else
      assignment = nodes.first
      unless nodes.size == 2 && assignment.is_a?(Prism::LocalVariableWriteNode) &&
        argument.is_a?(Prism::LocalVariableReadNode) && assignment.name == argument.name
        raise "unexpected local binding"
      end
      initializer = assignment.value
    end
    value =
      case initializer
      when Prism::IntegerNode
        [:index, initializer.value]
      when Prism::RangeNode
        unless initializer.exclude_end? && initializer.left.is_a?(Prism::IntegerNode) &&
          initializer.right.is_a?(Prism::IntegerNode)
          raise "unsupported range"
        end
        [:range, initializer.left.value, initializer.right.value]
      else raise "unsupported argument"
      end
    length = call.receiver.unescaped.length
    bounded =
      if value.first == :index
        (0...length).cover?(value.fetch(1))
      else
        start, stop = value.drop(1)
        0 <= start && start <= stop && stop <= length
      end
    raise "literal outside model" unless bounded
    message = call.message_loc
    { literal: call.receiver.unescaped, argument: value,
      selector: [message.start_line, message.start_character_column],
      message: [message.start_offset, message.length],
      opening: call.opening_loc.start_offset, closing: call.closing_loc.start_offset,
      operand: [argument.location.start_offset, argument.location.end_offset] }
  end

  def parts(text, first, stop, inserted)
    [text.byteslice(0...first), text.byteslice(first...stop), inserted, text.byteslice(stop..)]
  end

  def edits(data)
    original = data.fetch(:before).fetch(:syntax)
    first, last = original.fetch(:operand)
    replace = parts(BEFORE, first, last, "index")
    raise "different extracted operand" unless replace[1] == "0...2"
    middle = replace.values_at(0, 2, 3).join
    line_start = BEFORE.b.rindex("\n", first) + 1
    assignment = parts(middle, line_start, line_start, "    index = 0...2\n")
    raise "different actual extraction" unless assignment.values_at(0, 2, 3).join == EXTRACTED
    change = EXTRACTED.b.index("0...2")
    index = parts(EXTRACTED, change, change + replace[1].bytesize, "0")
    { replace:, assignment:, index: }
  end

  def inspect_case(text)
    shape = syntax(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      call = nil
      BoundCall.trace(dir, text, signature: SIGNATURE) do |typing|
        call = IndexOverload.index_call(typing, shape.fetch(:selector))
      end
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1[:code] }.sort]
      end
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Tray.new.value)\n")
      raise stderr unless status.success?
      { syntax: shape, call:, tools:, runtime: JSON.parse(stdout) }
    end
  end

  def report
    variants = { before: BEFORE, after: EXTRACTED, changed: EXTRACTED.sub("index = 0...2", "index = 0") }
    cases = variants.transform_values { inspect_case(_1) }
    { cases:, edits: edits(cases) }
  end

  def lean(data)
    lines = ["import Rbs.IndexExtraction", "import Rbs.EditTransport",
             "import Rbs.IndexOverload", "open Rbs.IndexExtraction Rbs.EditTransport Rbs.IndexOverload"]
    cases = data.fetch(:cases)
    data.fetch(:edits).each do |name, chunks|
      lines << "def edit_#{name} : Replacement := ⟨#{chunks.map { _1.bytes.inspect }.join(', ')}⟩"
    end
    cases.each do |name, row|
      syntax = row.fetch(:syntax)
      lines << "def opening_#{name} : Nat := #{syntax[:opening]}"
      lines << "def closing_#{name} : Nat := #{syntax[:closing]}"
      lines << "def selected_#{name} : Option Kind := some .#{row[:call][:selected]}"
      argument = syntax.fetch(:argument)
      words = [".#{argument.first}"] + argument.drop(1)
      lines << "def argument_#{name} : Argument := #{words.join(' ')}"
      lines << "example : evaluate #{syntax[:literal].dump}.toList argument_#{name} = #{row[:runtime].dump}.toList := by decide"
    end
    offset, size = cases.fetch(:before).fetch(:syntax).fetch(:message)
    lines << <<~LEAN
      example : before edit_replace = #{BEFORE.bytes.inspect} := by decide
      example : after edit_assignment = #{EXTRACTED.bytes.inspect} := by decide
      example : after edit_replace = before edit_assignment := by decide
      example : after edit_assignment = before edit_index := by decide
      example : transport edit_replace #{offset} #{size} = none := by decide
      example : (transport edit_replace opening_before 1).bind (fun p => transport edit_assignment p 1) =
          some opening_after := by decide
      example : (transport edit_replace closing_before 1).bind (fun p => transport edit_assignment p 1) =
          some closing_after := by decide
      example : transport edit_index opening_after 1 = some opening_changed := by decide
      example : transport edit_index closing_after 1 = some closing_changed := by decide
      example : sourceLine (before edit_replace) opening_before + 1 =
          sourceLine (after edit_assignment) opening_after := by decide
      example : argument_before = argument_after ∧ selected_before = selected_after := by decide
      example : selected_after ≠ selected_changed := by decide
      example : result selected_after = result selected_changed := by decide
      example : evaluate "tea".toList argument_after ≠ evaluate "tea".toList argument_changed := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = IndexExtraction.report
  puts ARGV == ["--lean"] ? IndexExtraction.lean(data) : JSON.pretty_generate(data)
end
