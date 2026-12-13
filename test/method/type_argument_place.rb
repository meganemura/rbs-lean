# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"
require_relative "../../script/type_argument_place"

data = TypeArgumentPlace.report
before = [["229", ["String"]], ["262", ["Symbol"]]]
extracted = [["226", ["String"]], ["280", ["Symbol"]]]
swapped = [["229", ["Symbol"]], ["262", ["String"]]]

raise data.dig(:rows, :before).inspect unless data.dig(:rows, :before) == before
raise data.dig(:rows, :extracted).inspect unless data.dig(:rows, :extracted) == extracted
raise data.dig(:rows, :swapped).inspect unless data.dig(:rows, :swapped) == swapped

runtime = { "value" => "same", "events" => %w[same used same] }
%i[before extracted swapped].each do |name|
  raise [name, data.dig(:ruby, name)].inspect unless data.dig(:ruby, name) == runtime
  scarp = data.dig(:scarp, name)
  raise scarp.inspect unless scarp[:diagnostics] == [] && scarp[:calls].size == 2 &&
    scarp[:calls].all? { |call|
      call[:kind] == "typed" && call[:decls] == ["::Tray#pick"] &&
        call[:return_type] == "::Symbol" && call[:arguments] == ["::Symbol"]
    }
end

def ask(request)
  bin = File.expand_path("../../.lake/build/bin/rbs-check", __dir__)
  out, status = Open3.capture2(bin, "--type-argument-pairs", stdin_data: JSON.generate(request) + "\n")
  abort out unless status.success?
  JSON.parse(out)
end

links = [%w[229 226], %w[262 280]]
base = {
  id: "places", beforeCalls: %w[229 262], afterCalls: %w[226 280], links: links,
  before: before, after: extracted
}
answer = ask(base.merge(id: "extract"))
raise answer.inspect unless answer == { "id" => "extract", "ok" => true, "failed" => [] }

one = ask(base.merge(id: "one", links: [%w[229 226]]))
raise one.inspect unless one == { "id" => "one", "ok" => false, "failed" => ["coverage"] }

changed = ask({
  id: "exchanged", beforeCalls: %w[229 262], afterCalls: %w[229 262],
  links: [%w[229 229], %w[262 262]], before: before, after: swapped
})
raise changed.inspect unless changed["ok"] == false && changed["failed"] == ["type_arguments"] &&
  changed["witness"] == { "site" => "229", "afterSite" => "229", "before" => ["String"], "after" => ["Symbol"] }

Dir.mktmpdir do |dir|
  path = File.join(dir, "PlaceProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentPlace.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep both places and exchange the two type arguments.
  fabricated = Marshal.load(Marshal.dump(data))
  fabricated[:rows][:extracted] = [["226", ["Symbol"]], ["280", ["String"]]]
  File.write(path, TypeArgumentPlace.lean(fabricated))
  out, err, status = Open3.capture3(*command)
  raise "expected the exchanged selectors to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("observed_extracted")
end

puts "Selector place: the two pick(:same) calls stay distinct through the extract."
puts "Lean rejected one site for both, and an exchange of their type arguments."
