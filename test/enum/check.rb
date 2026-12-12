# frozen_string_literal: true

# Both static checks use the same source as the Rails reproduction.
# A second run changes only how the key is passed to the writer.
require "open3"
require "tmpdir"
require "yaml"
require "scarp"
require "rbs"

def members(path, owner)
  decls = RBS::Parser.parse_signature(File.read(path)).last
  matches = decls.select { |d| d.name.to_s == owner }
  abort "expected one #{owner}" unless matches.size == 1
  matches.first.members.grep(RBS::AST::Members::MethodDefinition)
end

signature = File.join(__dir__, "probe.rbs")
if ARGV.size == 1
  original = members(ARGV.first, "::Order::_Record")
  %i[status update_columns].each do |name|
    pair = [original, members(signature, "Order")].map do |group|
      methods = group.select { |m| m.name == name }
      abort "expected a single definition of #{name}" unless methods.size == 1 && methods.first.kind == :instance
      methods.first.overloads.map { |o| o.method_type.to_s }
    end
    abort "generated #{name} signature changed" unless pair.first == pair.last
  end
elsif !ARGV.empty?
  abort "Usage: ruby test/enum/check.rb [GENERATED_ORDER_RBS]"
end

source = File.read(File.join(__dir__, "probe.rb"))
control = source.sub('"status" =>', 'status:')
commands = {
  "Steep" => [{}, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1"],
  "Scarp" => [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]
}
Dir.mktmpdir do |dir|
  File.write("#{dir}/Steepfile", "target :app do\n  signature 'probe.rbs'\n  check 'probe.rb'\nend\n")
  File.write("#{dir}/probe.rbs", File.read(signature))
  [source, control].each_with_index do |text, index|
    File.write("#{dir}/probe.rb", text)
    commands.each do |name, args|
      path = "#{dir}/#{name}-#{index}.yml"
      output, status = Open3.capture2e(*args, "--save-expectations=#{path}", chdir: dir)
      abort output unless status.success?
      diagnostics = YAML.safe_load_file(path).flat_map do |file|
        file.fetch("diagnostics").map { |d| [file.fetch("file"), d.dig("range", "start", "line"), d.fetch("code")] }
      end
      expected = index.zero? ? [] : [["probe.rb", 3, "Ruby::UnresolvedOverloading"]]
      abort "#{name} changed: #{diagnostics.inspect}" unless diagnostics == expected
    end
  end
end
puts "Steep and Scarp accepted the string key and rejected the keyword control."
