# frozen_string_literal: true

require_relative "../script/matrix"

mode = "--type-argument-pairs"
sites = ["use", "選ぶ"]
observations = [nil, [], ["::String", "::Integer"], ["::Integer", "::String"]]
sides = observations.repeated_permutation(2).flat_map do |args|
  rows = sites.zip(args)
  [rows, rows.reverse]
end
requests = sides.product(sides).each_with_index.map do |(before, after), i|
  { id: i.to_s, beforeCalls: sites, afterCalls: sites, links: sites.map { |site| [site, site] },
    before:, after: }
end
oracle(requests, mode).zip(requests).each do |answer, input|
  before = input.fetch(:before).to_h
  after = input.fetch(:after).to_h
  if before == after
    abort answer.inspect unless answer.fetch("ok") && answer.fetch("failed").empty? && !answer.key?("witness")
  else
    site, old, new = answer.fetch("witness").values_at("site", "before", "after")
    abort answer.inspect unless !answer.fetch("ok") && answer.fetch("failed") == ["type_arguments"] &&
      before.fetch(site) == old && after.fetch(site) == new && old != new
  end
end

base = requests.first.merge(id: "bad")
invalid = [
  { beforeCalls: [sites.first, sites.first] },
  { beforeCalls: ["", sites.last] },
  { before: [[sites.first, nil]] },
  { before: [[sites.first, nil], [sites.first, []]] },
  { after: [[sites.first, nil], ["extra", []]] },
  { before: [[sites.first, nil], [sites.last]] },
  { after: [[sites.first, nil], [sites.last, [1]]] },
  { before: [[sites.first, nil], [sites.last, [], "extra"]] },
  { links: [[sites.first]] },
  { extra: true }
]
missing = JSON.generate(base.reject { |key, _| key == :before })
duplicate_key = JSON.generate(base).sub(/\{/, '{"before":[],')

bin = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
input = invalid.map { JSON.generate(base.merge(_1)) } + [missing, duplicate_key]
input << JSON.generate(id: "empty", beforeCalls: [], afterCalls: [], links: [], before: [], after: [])
output, status = Open3.capture2(bin, mode, stdin_data: input.join("\n") + "\n")
rows = output.lines.map { JSON.parse(_1) }
abort output unless status.success? && rows.size == input.size &&
  rows.pop == { "id" => "empty", "ok" => true, "failed" => [] } &&
  rows.all? { _1.keys.sort == %w[error id] && _1.fetch("id") == "bad" }
puts "Checked #{requests.size} observed pairs and rejected #{invalid.size + 2} malformed inventories."
