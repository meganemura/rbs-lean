# frozen_string_literal: true

require_relative "../../script/bound_recovery"

data = BoundRecovery.reports
rows = data.fetch(:calls)
raise unless rows.size == 24 && rows.count { _1[:first] && _1[:second] } == 6
data[:workers].each do |mode, worker|
  errors = []
  unsupported = []
  rows.each do |row|
    id, group, method = row.values_at(:line, :group, :name)
    first, second = worker["checks"].fetch(id)
    trace = worker["trace"].fetch(id)
    p, b = row.values_at(:p, :b).map { "::#{_1}" }
    constant = method == "fixed"
    original = constant ? "::String" : "P"
    raise trace.inspect unless trace["before"] == "[P < ::String, B < #{original}] (P, B) -> B" &&
      trace["arguments"] == [p, b]
    raise first.inspect unless first["operands"] == [p, "::String"] && first["prefix"] == [] &&
      first["accepted"] == row[:first]
    prior = row[:first] ? p : "untyped"
    upper = mode == :installed || constant ? original : prior
    accepted = upper == "untyped" || b == upper
    raise second.inspect unless second["operands"] == [b, upper] && second["prefix"] == [prior] &&
      second["original"] == original && second["accepted"] == accepted
    actual = accepted ? b : "untyped"
    raise trace.inspect unless trace["substitution"] == [prior, actual] &&
      trace["after"] == "(#{prior}, #{actual}) -> #{actual}"
    if mode == :apply
      # Keep the original first decision even if the final type is concrete.
      raise row.inspect unless (row[:first] && row[:second]) == (first["accepted"] && accepted)
      if upper == "untyped"
        unsupported << [id, row[:second]]
      else
        raise row.inspect unless accepted == row[:second]
      end
    end
    [first, second].each do |check|
      errors << [id, "Ruby::TypeArgumentMismatchError"] unless check["accepted"]
    end
    if (group == :first_float && row[:first]) || (group == :second_float && accepted)
      errors << [id, "Ruby::ArgumentTypeMismatch"]
    end
  end
  required = mode == :apply ? [[1, true], [2, false], [9, true], [10, false], [17, true], [18, false]] : []
  raise unsupported.inspect unless unsupported == required
  raise worker["errors"].inspect unless worker["errors"] == errors.sort
end

data[:tools].each do |checker, tool|
  expected = data[:workers][:installed]["errors"]
  tool.each do |level, diagnostics|
    actual = diagnostics.map { _1.values_at(:line, :code) }.sort
    required = level == :default ? expected.select { _1.last == "Ruby::ArgumentTypeMismatch" } : expected
    raise [checker, actual].inspect unless actual == required
    diagnostics.each do |d|
      raise d.inspect unless d[:severity] == (d[:code] == "Ruby::TypeArgumentMismatchError" ? "HINT" : "ERROR")
    end
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundRecoveryProbe.lean")
  File.write(path, BoundRecovery.lean(data))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end

# This provider exercises the operation licensed by the first upper bound.
# A concrete return type in the checker need not mean the call returns.
raise data[:provider].inspect unless data[:provider] == { steep: [], scarp: [] }
example = BoundRecovery::PROVIDER.dup
rows.select { _1[:group] == :values }.each do |row|
  example << <<~RUBY_SOURCE
    begin
      value = #{row[:source]}
      puts value.class
    rescue NoMethodError => error
      raise unless error.name == :upcase && error.receiver == 1
      puts "upcase"
    end
  RUBY_SOURCE
end
out, err, status = Open3.capture3(Gem.ruby, "-e", example)
abort err unless status.success? && out.lines.map(&:chomp) == %w[upcase upcase Integer String] * 2
puts "Two upper bounds: 24 calls, 96 comparisons replayed, 6 successes through untyped (3 failed the raw second check)."
puts "Steep and Scarp reported 30 hints and 6 Float errors each. CRuby failed at upcase for all 4 invalid first values."
