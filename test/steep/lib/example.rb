class Example
  def read(h)
    h[:id] + 1
  end

  def pass(h)
    read(h)
  end
end

Example.new.pass({})
