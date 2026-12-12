class Basket
  def replace(items, value)
    items[0] = value
    raise ::ArgumentError if value.nil?
  end

  def publish(text, items, value)
    items[1] = value
    replace(items, value)
    text.accept(items[0])
  end
end
