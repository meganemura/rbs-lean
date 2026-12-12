class Basket
  def replace(items, value)
    raise ::ArgumentError if value.nil?
    items[0] = value
  end

  def publish(text, items, value)
    items[1] = value
    replace(items, value)
    text.accept(items[0])
  end
end
