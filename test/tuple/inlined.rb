class Basket
  def replace(items, value)
    items[0] = value
  end

  def publish(text, items, count, value)
    saved = text
    text = count
    replace(items, value)
    saved.accept(items[0])
  end
end
