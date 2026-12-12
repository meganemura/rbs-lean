class Scores
  def update(xs)
    xs[1] = 1
    xs.fetch(0).bit_length
  end

  def update_if_nonempty(xs)
    return 0 if xs.length < 1
    xs[1] = 1
    xs.fetch(0).bit_length
  end

  def clear_and_update(xs)
    return 0 if xs.length < 1
    xs.clear
    xs[1] = 1
    xs.fetch(0).bit_length
  end

  def clear_alias_and_update(xs)
    return 0 if xs.length < 1
    same_array = xs
    same_array.clear
    xs[1] = 1
    xs.fetch(0).bit_length
  end
end
