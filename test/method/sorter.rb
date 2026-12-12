# frozen_string_literal: true

require_relative "../../script/sorter"

abort "update test/Sorter.lean" unless File.read(File.expand_path("../Sorter.lean", __dir__)) == SorterUpdates.proof

def observe(sorter, input, lines)
  events = []
  trace = TracePoint.new(:line, :call, :return) do |event|
    if event.event == :line && event.method_id == :sort_decl && lines.include?(event.lineno) &&
       event.self.equal?(sorter)
      events << [:line, event.binding.local_variable_get(:decl), event.binding.local_variable_get(:members)]
    elsif event.event != :line && event.method_id == :update && event.self.is_a?(input.class)
      abort "unexpected owner" unless event.defined_class == input.class
      value = event.event == :call ? event.binding.local_variable_get(:members) : event.return_value
      events << [event.event, event.self, value]
    end
  end
  output = trace.enable { sorter.sort_decl(input) }
  abort events.inspect unless events.map(&:first) == %i[line call return] * 2
  [output, events.each_slice(3).to_a]
end

def check(sorter, input, projection, keys, contracts)
  checker, types, result_type = contracts
  result, groups = observe(sorter, input, projection[:lines])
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

source = SorterUpdates::SOURCE
versions = [true, false].repeated_permutation(2).map do |fresh|
  i = -1
  text = source.gsub("decl.update(members: _ = members)") do |call|
    i += 1
    fresh.fetch(i) ? call : "decl.update(members: _ = decl.members)"
  end
  projection = SorterUpdates.sender(text)
  abort "unexpected projection" unless fresh == projection[:fresh]
  # Execute only the installed Sorter and these three fixed mutations.
  klass = RBS::Sorter
  unless text == source
    klass = Class.new(RBS::Sorter)
    method = projection[:method]
    klass.class_eval(method.slice, "isolated_sort_decl", method.location.start_line)
  end
  [klass.new(Pathname(".")), projection]
end

SorterUpdates.programs.each do |name, program|
  keys = program[:constructor][:readers]
  contracts = KeywordUpdate.contracts(keys, klass: RBS::AST::Declarations.const_get(name, false))
  label = name == "Interface" ? "_Sample" : "Sample"
  versions.each do |sorter, projection|
    input = RBS::Parser.parse_signature("#{name.downcase} #{label}\n  def z: () -> void\n  def a: () -> void\nend\n").last.first
    names = check(sorter, input, projection, keys, contracts)
    abort "unexpected fixture ordering" unless names == (projection[:fresh].last ? %i[a z] : %i[z a])
  end
end
bad = ["decl.update(members: _ = other)", "decl.update(members: _ = members.dup)",
       "decl.update(members: _ = decl.name)", "decl.update(other: _ = members)",
       "decl.update(members: _ = members) { nil }", "other.update(members: _ = members)",
       "decl.update(members: _ = members); decl = nil"]
bad.each do |other|
  begin
    SorterUpdates.sender(source.sub("decl.update(members: _ = members)", other))
    abort "accepted unrelated edit"
  rescue ArgumentError
    next
  end
end
puts "Sorter: verified 3 update projections, 12 sorts and 24 calls with receivers, arguments and results."
puts "Flat fixtures exposed a stale first argument only in the intermediate result. Rejected #{bad.size} other edits."
