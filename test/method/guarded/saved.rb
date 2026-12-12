class Probe
  def run(discount, n, other)
    return 0 if n < 0
    saved = n
    n = other
    discount.price(saved).bit_length
  end
end
