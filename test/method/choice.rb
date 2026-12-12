# frozen_string_literal: true

# External implementation stub. Typecheck the client against the
# declaration, then independently check calls to this stub at runtime.
class Choice
  def initialize(answer)
    @answer = answer
  end

  def pick(_input)
    @answer
  end
end
