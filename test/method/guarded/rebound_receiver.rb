class Probe
  def run(discount, replacement, n)
    return 0 if n < 0
    saved = discount
    discount = replacement
    discount.price(n).bit_length
  end
end
