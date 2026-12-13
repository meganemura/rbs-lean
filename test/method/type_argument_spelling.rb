# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "../../script/type_argument_spelling"

data = TypeArgumentSpelling.report
runtime = { "value" => "same", "events" => %w[same used same] }

%i[before extracted].each do |name|
  row = data.fetch(name)
  raise [name, row[:ruby]].inspect unless row[:ruby] == runtime
  scarp = row.fetch(:scarp)
  raise scarp.inspect unless scarp[:diagnostics] == [] && scarp[:calls].size == 2 &&
    scarp[:calls].all? { |call|
      call[:kind] == "typed" && call[:decls] == ["::Tray#pick"] &&
        call[:return_type] == "::Symbol" && call[:arguments] == ["::Symbol"]
    }
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "SpellingProbe.lean")
  command = ["lake", "env", "lean", "-DwarningAsError=true", path]
  File.write(path, TypeArgumentSpelling.lean(data))
  out, err, status = Open3.capture3(*command)
  abort out + err unless status.success?

  # Keep the type arguments and claim the renamed selector is preserved.
  forged = TypeArgumentSpelling.lean(data).sub(
    'judge (bytes "pick") (bytes "saved") (some ["String"]) (some ["String"]) = .spelling',
    'judge (bytes "pick") (bytes "saved") (some ["String"]) (some ["String"]) = .preserved'
  )
  File.write(path, forged)
  out, err, status = Open3.capture3(*command)
  raise "expected the renamed selector to fail: #{out}#{err}" unless status.exitstatus == 1 &&
    out.include?("saved")
end

puts "Selector spelling: the extract replaces pick with saved and keeps the result."
puts "Lean rejected that pairing while the type arguments stay String."
