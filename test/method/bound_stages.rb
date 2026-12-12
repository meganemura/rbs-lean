# frozen_string_literal: true

require_relative "../../script/bound_stages"

def normalize(name)
  name.gsub(/A@\d+/, "A@fresh")
end

rows = BoundCall.calls
reports = BoundStages.reports
expected_counts = { installed: [12, 12, 1], rename: [12, 12, 1], apply: [4, 0, 4], both: [0, 0, 4] }
reports.each do |mode, data|
  rename, apply = BoundStages::MODES.fetch(mode)
  table, checks, trace, errors = data.values_at("table", "checks", "trace", "errors")
  raise unless table.transform_values { _1.values_at("source", "generated") } == {
    "Pair.new" => ["second", rename ? "second" : "first"], "Other.new" => ["second", "second"],
    "Plain.make" => ["second", "second"], "Plain.fixed" => ["fixed", "fixed"]
  }
  raise unless checks.keys.sort == rows.select { [:matrix, :float].include?(_1[:group]) }.map { _1[:line] }
  raise unless trace.keys.sort == rows.select { _1[:args] }.map { _1[:line] }
  expected = []
  differences = [0, 0]
  rows.each do |row|
    line, args, group, name = row.values_at(:line, :args, :group, :name)
    if group == :positional
      expected << [line, "Ruby::InsufficientPositionalArguments"]
      next
    end
    t = trace.fetch(line)
    spec = table.fetch(name)
    inputs = args.map { "::#{_1}" }
    raise t.inspect unless t["arguments"] == inputs && normalize(t["before"]) == normalize(spec["signature"])
    if [:short, :long].include?(group)
      expected << [line, group == :short ? "Ruby::InsufficientTypeArgument" : "Ruby::UnexpectedTypeArgument"]
      raise t.inspect unless t["after"] == "(untyped, untyped) -> ::Pair[untyped]" && !t["compared"]
      next
    end
    observation = checks.fetch(line)
    original, prefix, operands, accepted = observation.values_at("original", "prefix", "operands", "accepted")
    raise t.inspect unless t["compared"] == [inputs.last, original] && prefix == inputs.take(2)
    upper = spec["generated"]
    bound = { "first" => inputs[0], "second" => inputs[1], "fixed" => "::String" }.fetch(upper)
    raise observation.inspect unless operands == [inputs.last, apply ? bound : original]
    raise observation.inspect unless accepted == (inputs.last == (apply ? bound : original))
    if group == :matrix
      %w[source generated].each_with_index do |key, i|
        differences[i] += 1 unless accepted == (BoundCall.judge(spec[key].to_sym, args) == :accepted)
      end
    end
    if !accepted
      expected << [line, "Ruby::TypeArgumentMismatchError"]
    elsif group == :float
      expected << [line, "Ruby::ArgumentTypeMismatch"]
    end
    last = accepted ? inputs.last : "untyped"
    owner = name == "Other.new" ? "Other" : "Pair"
    raise t.inspect unless t["substitution"] == prefix + [last] &&
      t["after"] == "(#{inputs[1]}, #{last}) -> ::#{owner}[#{inputs[0]}]"
  end
  raise [mode, errors, expected].inspect unless errors == expected.sort
  counts = differences + [errors.count { _1.last == "Ruby::ArgumentTypeMismatch" }]
  raise [mode, counts].inspect unless counts == expected_counts.fetch(mode)
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundStagesProbe.lean")
  File.write(path, BoundStages.lean(reports))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?

  # Scarp is an independent baseline. Only the Steep workers receive changes.
  Dir.mkdir("#{dir}/sig")
  File.write("#{dir}/sig/probe.rbs", BoundCall::SIGNATURE)
  File.write("#{dir}/Steepfile", BoundCall::CONFIG)
  File.write("#{dir}/probe.rb", rows.map { _1[:source] }.join("\n") + "\n")
  actual = BoundCall.diagnostics(dir, :scarp, true).map { _1.values_at(:line, :code) }
  raise actual.inspect unless actual.sort == reports[:installed]["errors"]
end
puts "Steep workers (installed, rename, apply, both) disagreed with 12/12/4/0 of 32 source decisions."
puts "Float argument errors 1/1/4/4. Lean replayed 144 comparisons. Stock Scarp matched installed diagnostics."
