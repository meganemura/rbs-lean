# frozen_string_literal: true

# Input evidence only for the two closed client shapes in this fixture.
# Neither the Choice contract nor the observed type of pick is an input.
require "digest"
require "prism"
require "tmpdir"

module ChoiceInput
  Evidence = Data.define(:source_sha256, :origin, :argument, :call_span, :argument_span) do
    def verify!(source)
      raise ArgumentError, "stale expression evidence" unless source_sha256 == Digest::SHA256.hexdigest(source)
    end
  end

  module_function

  def span(node)
    [node.location.start_character_offset, node.location.end_character_offset].freeze
  end

  # Remove the entire call and any suffix. The isolated signature contains
  # no pick method and there is no result context for the local variable.
  def local_type(source, expression)
    Dir.mktmpdir("choice-local") do |root|
      Dir.mkdir("#{root}/lib")
      Dir.mkdir("#{root}/sig")
      File.write("#{root}/Steepfile", "target :app do\n  signature 'sig'\n  check 'lib'\nend\n")
      File.write("#{root}/sig/neutral.rbs", <<~RBS)
        class Choice
        end
        class Client
          def consume: (Choice) -> untyped
        end
      RBS
      path = "lib/neutral.rb"
      location = expression.location
      prefix = source.byteslice(0...location.start_offset)
      File.write("#{root}/#{path}", prefix + "nil\n  end\nend\n")
      steep = Tydy::SteepCalls.new(root)
      steep.calls
      before = steep.locals_at(path, location.start_line, location.start_character_column)
      type = before&.fetch(:key, nil)&.to_s
      raise ArgumentError, "missing or unsupported isolated local" unless type == "::Integer"
      type
    end
  end

  def extract(source)
    # Verify exact fixture bytes before relying on the isolated prefix.
    # Extra calls, comments, writes and alternate bindings are unsupported.
    number = /(?:0|[1-9][0-9]*)/
    expression = /(?:choice\.pick\(#{number}\)|key = #{number}\n    choice\.pick\(key\))/
    valid = /\Aclass Client\n  def consume\(choice\)\n    #{expression}(?:\.upcase|\.bit_length)?\n  end\nend\n\z/
    raise ArgumentError, "unsupported client shape" unless valid.match?(source)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    method = parsed.value.statements.body.fetch(0).body.body.fetch(0)
    last = method.body.body.last
    call = last.name == :pick ? last : last.receiver
    arg = call.arguments.arguments.fetch(0)
    origin, argument = case arg
                       when Prism::IntegerNode then ["literal", arg.value.to_s]
                       when Prism::LocalVariableReadNode then ["isolated_local", local_type(source, last)]
                       else raise ArgumentError, "unsupported expression"
                       end
    Evidence.new(Digest::SHA256.hexdigest(source).freeze, origin.freeze, argument.freeze, span(call), span(arg))
  end
end
