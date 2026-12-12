class Basket
  def replace(items, value)
    items[0] = value
  end

  def publish(text, items, count, value)
    saved = text
    text = count
    replace(items, value)
    later = items
    saved.accept(later[0])
  end
end
