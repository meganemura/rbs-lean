# frozen_string_literal: true

# Both arguments match the RBS at entry. A write through the wider view
# invalidates the caller's assumption about the first slot.
class Cart
  def change(amount, text)
    amount[0] = text
  end

  def total(amount, text)
    change(amount, text)
    amount[0].bit_length
  end
end
