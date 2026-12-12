class Discount
  def price(amount)
    return nil if amount < 0
    return 0 if amount == 0
    amount + 1
  end
end

class Seasonal < Discount
  def price(n)
    return nil if n <= 0
    n + 1
  end
end
