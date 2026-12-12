class Client
  def consume(choice, sink, other)
    saved = sink
    sink = other
    saved.accept(choice.pick(1))
  end
end
