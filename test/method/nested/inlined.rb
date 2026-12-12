class Client
  def consume(choice, sink, other)
    sink = other
    sink.accept(choice.pick(1))
  end
end
