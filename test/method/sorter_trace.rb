# frozen_string_literal: true

require_relative "../../script/sorter"

module SorterTrace
  module_function

  Frame = Data.define(:input, :groups, :result)
  CLASSES = SorterUpdates::NAMES.map { RBS::AST::Declarations.const_get(_1, false) }.freeze

  # Execute only the installed Sorter and the three fixed mutations.
  def version(fresh)
    source = SorterUpdates::SOURCE
    i = -1
    text = source.gsub("decl.update(members: _ = members)") do |call|
      i += 1
      fresh.fetch(i) ? call : "decl.update(members: _ = decl.members)"
    end
    projection = SorterUpdates.sender(text)
    abort "unexpected projection" unless fresh == projection[:fresh]
    klass = RBS::Sorter
    unless text == source
      klass = Class.new(RBS::Sorter)
      method = projection[:method]
      klass.class_eval(method.slice, "isolated_sort_decl", method.location.start_line)
    end
    [klass.new(Pathname(".")), projection]
  end

  # Keep each recursive invocation's updates separate even for a class
  # nested in another class. Completed frames appear child first.
  def observe(sorter, input, lines)
    stack = []
    frames = []
    trace = TracePoint.new(:line, :call, :return) do |event|
      if event.method_id == :sort_decl && event.self.equal?(sorter)
        case event.event
        when :call
          decl = event.binding.local_variable_get(:decl)
          stack << [decl, []]
        when :line
          next unless lines.include?(event.lineno)
          stack.last.last << [:line, event.binding.local_variable_get(:decl), event.binding.local_variable_get(:members)]
        when :return
          decl, events = stack.pop
          next unless CLASSES.include?(decl.class)
          abort events.inspect unless events.map(&:first) == %i[line call return] * lines.size
          frames << Frame.new(decl, events.each_slice(3).to_a, event.return_value)
        end
      elsif event.event != :line && event.method_id == :update && CLASSES.include?(event.self.class)
        abort "unexpected owner" unless event.defined_class == event.self.class
        value = event.event == :call ? event.binding.local_variable_get(:members) : event.return_value
        stack.last.last << [event.event, event.self, value]
      end
    end
    output = trace.enable { sorter.sort_decl(input) }
    abort "unbalanced sort" unless stack.empty? && frames.last&.result.equal?(output)
    frames
  end

  def check(frame, projection, keys, contracts)
    checker, types, result_type = contracts
    input, groups, result = frame.input, frame.groups, frame.result
    receiver = input
    observed = groups.map do |line, call, ret|
      abort "wrong receiver" unless [line, call, ret].all? { _1[1].equal?(receiver) }
      current, arg, updated = line.last, call.last, ret.last
      abort "ambiguous origins" if current.equal?(receiver.members)
      abort "unexpected argument" unless arg.equal?(current) || arg.equal?(receiver.members)
      abort "wrong argument type" unless checker.value(arg, types.fetch(:members))
      abort "wrong result" unless checker.value(updated, result_type) && !updated.equal?(receiver)
      keys.each do |key|
        expected = key == :members ? arg : input.public_send(key)
        value = updated.public_send(key)
        abort "wrong reader #{key}" unless value.equal?(expected) && checker.value(value, types.fetch(key))
      end
      receiver = updated
      arg.equal?(current)
    end
    abort "wrong final object" unless receiver.equal?(result)
    abort "source and trace disagree" unless projection[:fresh] == observed
    abort "final comparison" unless result.members.equal?(groups.last.first.last) == observed.last
    abort "trace comparison" unless groups.all? { |line, _, ret| line.last.equal?(ret.last.members) } == observed.all?
    result.members.map(&:name)
  end
end
