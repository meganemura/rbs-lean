# frozen_string_literal: true

require_relative "type_argument_owner"

module TypeArgumentPrecedence
  module_function

  SIGNATURE = <<~RBS
    class Probe
      def self.pick: [A] (A) -> Symbol
      def self.run: () -> untyped
    end
  RBS

  METHODS = { data: "Data.define", struct: "Struct.new" }.freeze

  def clients
    METHODS.flat_map do |label, method|
      [false, true].repeated_permutation(3).map do |opening, terminal, block|
        start = opening ? " # $ untyped" : ""
        tail = terminal ? " #: untyped" : ""
        ending = block ? ") do\n    Probe.pick(1) # $ Integer\n  end" : ")"
        text = <<~RUBY
          class Probe
            def self.pick(_value) = :field
            def self.run
              record = #{method}(#{start}
                Probe.pick(1) # $ String
              #{ending}#{tail}
              record.members
            end
          end
        RUBY
        [label, text, opening, terminal, block]
      end
    end
  end

  def wrappers
    send = "Data.define(\n  pick() # $ Integer\n)"
    {
      same_line_array: "[#{send}] #: untyped\n",
      opening_survives_array: "[#{send.sub('Data.define(', 'Data.define( # $ String')}] #: untyped\n",
      assignment: "value = #{send} #: untyped\n",
      return_value: "def result\nreturn #{send} #: untyped\nend\n",
      following_line_assertion: "[#{send}\n] #: untyped\n",
      ordinary_comment: "#{send} # comment with #: untyped\n"
    }
  end

  def syntax(text, factory)
    TypeArgumentOwner.attached(text, "probe.rb", factory).map { _1.values_at(:comment, :name) }
  end

  def observe(text, factory)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), BoundCall::CONFIG)
      tools = %i[steep scarp].to_h do |tool|
        [tool, BoundCall.diagnostics(dir, tool, false).map { _1.values_at(:line, :code) }]
      end
      traces = BoundCall.trace(dir, text, signature: SIGNATURE).transform_values { _1.fetch(:arguments) }
      stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\nputs JSON.generate(Probe.run)\n")
      raise stderr unless status.success?
      { attached: syntax(text, factory), traces:, tools:, runtime: JSON.parse(stdout) }
    end
  end

  def report
    environment = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    factory = Steep::AST::Types::Factory.new(builder: RBS::DefinitionBuilder.new(env: environment))
    observed = clients.map do |label, text, opening, terminal, block|
      { label:, opening:, terminal:, block: }.merge(observe(text, factory))
    end
    { clients: observed, wrappers: wrappers.transform_values { syntax(_1, factory) } }
  end

  def lean(data)
    lines = ["import Rbs.TypeArgumentPrecedence", "open Rbs.TypeArgumentPrecedence"]
    data.fetch(:clients).each_with_index do |row, index|
      form = "form#{index}"
      flags = row.values_at(:opening, :terminal, :block)
      lines << "def #{form} : Form := ⟨#{flags.join(', ')}⟩"
      attached = row[:attached].map(&:first)
      lines << "example : outerAttached #{form} = #{attached.include?(4)} := by decide"
      lines << "example : interiorVisible #{form} = #{attached.include?(5)} := by decide"
      lines << "example : bodyVisible #{form} = #{attached.include?(7)} := by decide"
      lines << "example : outerRead #{form} = #{row[:traces].key?(4)} := by decide"
      lines << "example : interiorVisible #{form} = #{row[:traces].key?(5)} := by decide"
      lines << "example : bodyVisible #{form} = #{row[:traces].key?(7)} := by decide"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentPrecedence.report
  puts ARGV == ["--lean"] ? TypeArgumentPrecedence.lean(data) : JSON.pretty_generate(data)
end
