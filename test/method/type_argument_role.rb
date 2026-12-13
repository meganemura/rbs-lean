# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require_relative "../../script/type_argument_role"

data = TypeArgumentRole.report
rows = [%w[outer Symbol], %w[inner String]].map { |role, type| [role, [type]] }
copied = [["outer", ["Symbol"]], ["inner", ["Symbol"]]]

raise data.dig(:before, :rows).inspect unless data.dig(:before, :rows) == rows
raise data.dig(:extracted, :rows).inspect unless data.dig(:extracted, :rows) == rows
raise data.dig(:copied, :rows).inspect unless data.dig(:copied, :rows) == copied

runtime = { "value" => "inner", "events" => %w[inner outer] }
%i[before extracted copied].each do |name|
  row = data.fetch(name)
  raise [name, row[:ruby]].inspect unless row[:ruby] == runtime
  raise row[:scarp].inspect unless row[:scarp][:diagnostics] == []
  calls = row[:scarp][:calls]
  raise calls.inspect unless calls.size == 2 && calls.all? { |call|
    call[:kind] == "typed" && call[:decls] == ["::Tray#pick"] && call[:return_type] == "::Symbol"
  }
  arguments = calls.map { _1[:arguments] }.sort
  raise arguments.inspect unless arguments == [["::Symbol"], ["::Symbol", "::Symbol"]]
end

def ask(request)
  bin = File.expand_path("../../.lake/build/bin/rbs-check", __dir__)
  out, status = Open3.capture2(bin, "--type-argument-pairs", stdin_data: JSON.generate(request) + "\n")
  abort out unless status.success?
  JSON.parse(out)
end

calls = %w[outer inner]
links = [%w[outer outer], %w[inner inner]]
base = { id: "roles", beforeCalls: calls, afterCalls: calls, links: links, before: rows, after: rows }
answer = ask(base.merge(id: "extract", after: data.dig(:extracted, :rows)))
raise answer.inspect unless answer == { "id" => "extract", "ok" => true, "failed" => [] }
answer = ask(base.merge(id: "inline", before: data.dig(:extracted, :rows)))
raise answer.inspect unless answer == { "id" => "inline", "ok" => true, "failed" => [] }

named = ask(base.merge(id: "method", links: [%w[pick pick]]))
raise named.inspect unless named == { "id" => "method", "ok" => false, "failed" => ["coverage"] }

changed = ask(base.merge(id: "copied", after: copied))
raise changed.inspect unless changed["ok"] == false && changed["failed"] == ["type_arguments"] &&
  changed["witness"] == { "site" => "inner", "afterSite" => "inner", "before" => ["String"], "after" => ["Symbol"] }

Dir.mktmpdir do |dir|
  path = File.join(dir, "RoleProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentRole.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep both roles and both Ruby results, and copy outer's arguments onto inner.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:extracted][:rows] = copied
  File.write(path, TypeArgumentRole.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the copied arguments to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_extracted")
end

puts "Role identity: two pick calls stay distinct through extract and inline."
puts "Lean rejected a method-name pairing and a copy of one call's type arguments."
