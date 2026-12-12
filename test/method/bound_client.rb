# frozen_string_literal: true

require_relative "../../script/bound_client"

data = BoundClient.reports
rows = data[:calls]
raise unless rows.size == 8 && BoundClient::PROVIDERS.values.uniq.size == 3
raise if BoundClient::PROVIDERS[:direct].include?("upcase")
expected = { first: %w[firstFailed firstFailed consumerFailed ok],
             second: %w[secondFailed ok secondFailed ok],
             direct: %w[consumerFailed ok consumerFailed ok] }
data[:runtime].each do |provider, actual|
  raise unless actual.size == rows.size
  rows.zip(actual, expected.fetch(provider) * 2).each do |row, observation, site|
    raise observation.inspect unless BoundClient.outcome(observation, row) == ".#{site}"
    delivered = %w[consumerFailed ok].include?(site)
    raise observation.inspect unless observation["delivered"] == delivered &&
      observation["value"] == (delivered ? row[:b] : nil)
    if site == "ok"
      raise observation.inspect unless observation["final"] == "B"
    else
      receiver = site == "firstFailed" ? row[:p] : row[:b]
      raise observation.inspect unless observation["operation"] == "upcase" &&
        observation["receiver"] == receiver && !observation.key?("final")
    end
  end
end

# Same success value or same exception operation and receiver can conceal
# a change to whether the caller even received its local variable.
pairs = data[:runtime][:second].zip(data[:runtime][:direct])
raise unless pairs.count { |left, right| left["delivered"] != right["delivered"] } == 4
pairs.each do |left, right|
  keys = %w[final receiver operation]
  raise unless left.values_at(*keys) == right.values_at(*keys)
end

data[:tools].each_value do |tool|
  raise tool.inspect unless tool[:providers] == { first: [], second: [], direct: [] } && tool[:default].empty?
  hints = tool[:hints]
  raise hints.inspect unless hints.map { _1[:line] }.sort == [1, 1, 3, 3, 5, 7, 9, 9, 11, 13]
  raise hints.inspect unless hints.all? { _1[:severity] == "HINT" && _1[:code] == "Ruby::TypeArgumentMismatchError" }
end

data[:workers].each do |mode, worker|
  errors = []
  raise unless worker["types"].size == rows.size
  rows.zip(worker["types"]).each do |row, types|
    line = row[:line]
    p = row[:p].is_a?(String)
    b = row[:b].is_a?(String)
    fixed = row[:method] == "fixed"
    second = fixed ? b : mode == :apply && (!p || b)
    first_check, second_check = worker["checks"].fetch(line.to_s)
    raise unless first_check["accepted"] == p && second_check["accepted"] == second
    result = second ? (b ? "::String" : "::Integer") : "untyped"
    raise types.inspect unless types == [result, result, result == "::String" ? "::String" : "untyped"]
    raise unless worker["trace"].fetch(line.to_s)["after"].end_with?(" -> #{result}")
    [p, second].each { |valid| errors << [line, "Ruby::TypeArgumentMismatchError"] unless valid }
    errors << [line + 1, "Ruby::NoMethod"] if result == "::Integer"
  end
  raise worker["errors"].inspect unless worker["errors"] == errors.sort
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundClientProbe.lean")
  File.write(path, BoundClient.lean(data))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "Bound clients: 24 CRuby outcomes replayed. Four matching NoMethodErrors moved between provider and client."
puts "Both CLIs accepted all three providers and gave ten hints on the clients. The Steep worker detected one Integer receiver."
