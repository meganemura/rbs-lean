class Basket
  def replace(items, value)
    raise ::ArgumentError if value.nil?
    items[0] = value
  end

  def publish(text, items, value)
    saved = items[0]
    begin
      items[1] = value
      replace(items, value)
      text.accept(items[0])
    ensure
      items[0] = saved
    end
  end
end
