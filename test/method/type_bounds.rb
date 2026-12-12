# frozen_string_literal: true

require_relative "../../script/type_bounds"

rbs_only = ARGV == ["--rbs-only"]
raise "wrong RBS bundle" unless RBS::VERSION == (rbs_only ? "4.3.0" : "4.2.0")
unless rbs_only
  require "yaml"
  require_relative "diagnostics"
end

def expected_projection(slot, name)
  direct = slot == :result
  member = slot.to_s.start_with?("method_")
  key = slot.to_s.split("_").last.to_sym
  { ordinary: [direct ? "#{name}?" : "X?"], method_bounds: member ? [name] : [],
    all_bounds: direct ? [] : [name], direct: direct ? {} : { key => name } }
end

def check_rbs(row)
  slot = row.fetch(:slot)
  exists = row[:state] == :both
  name = exists ? TypeBounds::PATH : row.fetch(:spelling)
  raise row.inspect unless row[:exists] == exists
  raise row.inspect unless row[:parsed] == expected_projection(slot, row[:spelling])
  raise row.inspect unless row[:resolved] == expected_projection(slot, name)
  method_bound = [:method_upper, :method_lower].include?(slot)
  expected = if method_bound
               "[X #{TypeBounds::SLOTS.fetch(slot)} #{name}] () -> X?"
             elsif slot == :result
               !exists && UseMapCheck::STRICT ? :missing : "() -> #{name}?"
             else
               "() -> X?"
             end
  raise row.inspect unless row[:built] == expected
  raise row.inspect unless row[:validated] == (exists || method_bound ? :ok : :missing)
end

def check_diagnostics(row)
  slot, spelling, state = row.values_at(:slot, :spelling, :state)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/kept.rbs", TypeBounds.fixture(slot, spelling, state))
    File.write("#{dir}/client.rb", TypeBounds::CLIENT)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'client.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    warnings = []
    if state == :sibling && [:class_upper, :class_default, :result].include?(slot)
      warnings << ["sig/kept.rbs", slot == :result ? 8 : 7, "RBS::UnknownTypeName"]
      warnings << warnings.first if slot == :result # Both tools report the direct return twice.
    end
    extra = []
    if state == :sibling && slot == :class_default
      extra << ["client.rb", 5, "Ruby::MethodBodyTypeMismatch"]
    end
    raise [slot, spelling, state, steep, scarp].inspect unless steep == warnings && scarp.sort == extra + warnings
  end
end

%w[Lib::Gone ::Lib::Gone].each do |spelling|
  begin
    RBS::Parser.parse_signature(TypeBounds.fixture(:method_default, spelling, :both))
    abort "unexpected method type parameter default support"
  rescue RBS::ParsingError => e
    raise unless e.location.source == "="
  end
end
# The method body never constructs the missing class. Signature errors
# and caller diagnostics do not imply a runtime failure on this input.
out, err, status = Open3.capture3(Gem.ruby, "-e",
  TypeBounds::CLIENT + "p Caller.new.read(Kept.new)\n")
abort "unexpected Ruby result #{out} #{err}" unless status.success? && out == "nil\n"
rows = TypeBounds.rows
raise "wrong corpus" unless rows.size == 24
rows.each { check_rbs(_1) }
Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeBoundsProbe.lean")
  File.write(path, TypeBounds.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "RBS #{RBS::VERSION} checked 24 snapshots. Validation missed both method bounds in both spellings."
unless rbs_only
  rows.each { check_diagnostics(_1) }
  puts "Steep and Scarp missed both method bounds and the class lower bound. Compared signature and caller diagnostics."
end
