# frozen_string_literal: true

require_relative "../../script/bound_call"

def normalize(name)
  name.gsub(/A@\d+/, "A@fresh")
end

report = BoundCall.report
rows = report.fetch(:calls)
matrix = rows.select { _1[:group] == :matrix }
raise unless matrix.size == 32 && rows.size == 39
raise unless report[:table].transform_values { _1.values_at(:source, :generated) } == {
  "Pair.new" => [:second, :first], "Other.new" => [:second, :second],
  "Plain.make" => [:second, :second], "Plain.fixed" => [:fixed, :fixed]
}
raise unless matrix.count { _1[:decisions][:source] != _1[:decisions][:generated] } == 4
raise unless matrix.count { _1[:decisions][:generated] == :accepted } == 16
raise unless report[:trace].keys.sort == rows.select { _1[:args] }.map { _1[:line] }
expected = []
rows.each do |row|
  line, args, group, name = row.values_at(:line, :args, :group, :name)
  if group == :positional
    expected << [line, "Ruby::InsufficientPositionalArguments", "ERROR"]
    next
  end
  trace = report[:trace].fetch(line)
  inputs = args.map { "::#{_1}" }
  raise trace.inspect unless trace[:arguments] == inputs
  raise trace.inspect unless normalize(trace[:before]) == normalize(report[:table].fetch(name)[:signature])
  if [:short, :long].include?(group)
    verdict, diagnostic = group == :short ? [:tooFew, "InsufficientTypeArgument"] : [:tooMany, "UnexpectedTypeArgument"]
    raise row.inspect unless row[:decisions].values.uniq == [verdict]
    expected << [line, "Ruby::#{diagnostic}", "HINT"]
    raise trace.inspect unless trace[:after] == "(untyped, untyped) -> ::Pair[untyped]" && !trace[:compared]
    next
  end

  # The trace observes the compared types before instantiation and the
  # substitution actually used. The model substitutes earlier slots first.
  bound = { "Pair.new" => "A", "Other.new" => "P", "Plain.make" => "P", "Plain.fixed" => "::String" }.fetch(name)
  raise trace.inspect unless trace[:earlier] == inputs.take(2) && trace[:compared] == [inputs.last, bound]
  accepted = bound == "::String" && args.last == "String"
  if !accepted
    expected << [line, "Ruby::TypeArgumentMismatchError", "HINT"]
  elsif group == :float
    expected << [line, "Ruby::ArgumentTypeMismatch", "ERROR"]
  end
  last = accepted ? "::String" : "untyped"
  owner = name == "Other.new" ? "Other" : "Pair"
  raise trace.inspect unless trace[:substitution] == inputs.take(2) + [last] &&
    trace[:after] == "(#{inputs[1]}, #{last}) -> ::#{owner}[#{inputs[0]}]"
end

report[:tools].each do |checker, data|
  data.each do |mode, diagnostics|
    actual = diagnostics.map { _1.values_at(:line, :code, :severity) }
    required = mode == :default ? expected.select { _1.last == "ERROR" } : expected
    raise [checker, mode, actual].inspect unless actual.sort == required.sort
    diagnostics.each do |d|
      next unless d[:code] == "Ruby::TypeArgumentMismatchError"
      sub, sup = report[:trace].fetch(d[:line])[:compared]
      raise d.inspect unless d[:message].include?("#{sub} <: #{sup}")
    end
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundCallProbe.lean")
  File.write(path, BoundCall.lean(report))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end

# Run the exact two Float constructor calls in a fresh process. The
# annotations are comments in Ruby. The provider records the actual values.
runtime = +<<~RUBY_SOURCE
  class Pair
    def initialize(a, b)
      p [self.class.name, a, b]
    end
  end
  class Other < Pair
  end
RUBY_SOURCE
rows.select { _1[:group] == :float && _1[:name].end_with?(".new") }.each { runtime << _1[:source] + "\n" }
out, err, status = Open3.capture3(Gem.ruby, "-e", runtime)
abort err unless status.success? && out.lines.map(&:chomp) == ['["Pair", "a", 1.5]', '["Other", "a", 1.5]']
puts "Explicit bounds: 32 applications, 4 changed decisions, 28 hints and no default diagnostics on the matrix."
puts "Steep traced 38 explicit applications. Both checkers reported the Float only with the fixed upper bound."
