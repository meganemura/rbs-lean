# frozen_string_literal: true
class Ticket
  def show(data = "jam", name: "none")
    name
  end
  def run
    name = "tea"
    show(name:)
  end
end
