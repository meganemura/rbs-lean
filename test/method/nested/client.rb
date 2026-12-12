class Client
  def consume(choice, sink)
    sink.accept(choice.pick(1))
  end
end
