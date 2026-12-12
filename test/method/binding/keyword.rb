# frozen_string_literal: true
class Ticket
  def show(data = "jam", name: "none")
    name
  end
  def run
    show(name: "tea")
  end
end
