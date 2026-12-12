class Probe
  def run(discount, n)
    return 0 if n < 0
    discount.price(n).bit_length
  end
end
