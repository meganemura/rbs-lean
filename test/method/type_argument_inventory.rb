# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require_relative "../../script/type_argument_inventory"

data = TypeArgumentInventory.report

def listed(rows)
  rows.map { |name, types| [name, types&.first] }
end

raise data.inspect unless listed(data.dig(:before, :rows)) == [%w[use Symbol], %w[pick String]] &&
  listed(data.dig(:extracted, :rows)) == listed(data.dig(:before, :rows))
raise data.dig(:collapsed, :rows).inspect unless data.dig(:collapsed, :rows) == [["use", ["String"]], ["pick", nil]]

%i[before extracted collapsed].each do |name|
  row = data.fetch(name)
  raise row.inspect unless row[:ruby] == { "value" => "tea", "events" => %w[pick use] }
  raise row.inspect unless row[:scarp][:diagnostics] == []
  calls = row[:scarp][:calls]
  pick = calls.find { _1[:method] == "pick" }
  use = calls.find { _1[:method] == "use" }
  raise calls.inspect unless pick && use &&
    pick[:kind] == "typed" && pick[:decls] == ["::Tray#pick"] && pick[:return_type] == "::Symbol" &&
    use[:kind] == "typed" && use[:decls] == ["::Tray#use"] && use[:return_type] == "untyped" &&
    use[:argument] == "::Symbol"
end

def ask(request)
  bin = File.expand_path("../../.lake/build/bin/rbs-check", __dir__)
  out, status = Open3.capture2(bin, "--type-argument-pairs", stdin_data: JSON.generate(request) + "\n")
  abort out unless status.success?
  JSON.parse(out)
end

round_rows = data.dig(:before, :rows)
links = [%w[use use], %w[pick pick]]
calls = %w[use pick]
base = TypeArgumentInventory.request("round", calls, calls, links, round_rows, round_rows)
answer = ask(base.merge(id: "extract", after: data.dig(:extracted, :rows)))
raise answer.inspect unless answer == { "id" => "extract", "ok" => true, "failed" => [] }
answer = ask(base.merge(id: "inline", before: data.dig(:extracted, :rows), after: round_rows))
raise answer.inspect unless answer == { "id" => "inline", "ok" => true, "failed" => [] }

dropped = ask(base.merge(id: "dropped", links: [%w[use use]]))
raise dropped.inspect unless dropped == { "id" => "dropped", "ok" => false, "failed" => ["coverage"] }

reused_rows = [["use", ["Symbol"]], ["pick", nil]]
reused = ask(base.merge(id: "reused", after: reused_rows))
raise reused.inspect unless reused["ok"] == false && reused["failed"] == ["type_arguments"] &&
  reused["witness"] == { "site" => "pick", "afterSite" => "pick", "before" => ["String"], "after" => nil }

other = ask(base.merge(id: "other", afterCalls: %w[use keep], after: [["use", ["Symbol"]], ["keep", nil]]))
raise other.inspect unless other == { "id" => "other", "ok" => false, "failed" => ["coverage"] }

crossed = ask(base.merge(id: "crossed", links: [%w[use pick], %w[pick use], %w[use use]]))
raise crossed.inspect unless crossed == { "id" => "crossed", "ok" => false, "failed" => ["correspondence"] }

Dir.mktmpdir do |dir|
  path = File.join(dir, "InventoryProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentInventory.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the round trip's calls and put the other program's omitted pick on this one.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:extracted][:rows] = reused_rows
  File.write(path, TypeArgumentInventory.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the reused omission to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_extracted")
end

puts "Call inventory: extract and inline keep both sites."
puts "Lean rejected a dropped call and an omission taken from the other program."
