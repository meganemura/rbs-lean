# frozen_string_literal: true

# Both static checks use the same source as the Rails reproduction.
# A second run changes only how the key is passed to the writer.
require "fileutils"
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
checkout = ARGV.first if ARGV.size == 1 && File.directory?(ARGV.first)
if ARGV.size == 1
  generated = checkout ? File.join(checkout, "test/fixture/shop/sig/railscan/order.rbs") : ARGV.first
  original = members(generated, "::Order::_Record")
  %i[status update_columns].each do |name|
    pair = [original, members(signature, "Order")].map do |group|
      methods = group.select { |m| m.name == name }
      abort "expected a single definition of #{name}" unless methods.size == 1 && methods.first.kind == :instance
      methods.first.overloads.map { |o| o.method_type.to_s }
    end
    abort "generated #{name} signature changed" unless pair.first == pair.last
  end
elsif !ARGV.empty?
  abort "Usage: ruby test/enum/check.rb [GENERATED_ORDER_RBS | RAILSCAN_CHECKOUT]"
end

source = File.read(File.join(__dir__, "probe.rb"))
control = source.sub('"status" =>', 'status:')
commands = {
  "Steep" => [{}, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1"],
  "Scarp" => [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]
}
Dir.mktmpdir do |dir|
  if checkout
    # Match the signature environment used by the standalone shop tests.
    FileUtils.cp_r(File.join(checkout, "test/fixture/shop/sig"), "#{dir}/sig")
    FileUtils.cp(File.join(checkout, "test/support/rails.rbs"), "#{dir}/sig/rails.rbs")
    File.write("#{dir}/sig/enum_probe.rbs", "class EnumProbe\n  def run: (Order) -> String\nend\n")
  else
    Dir.mkdir("#{dir}/sig")
    FileUtils.cp(signature, "#{dir}/sig/probe.rbs")
  end
  File.write("#{dir}/Steepfile", <<~STEEP)
    target :app do
      signature "sig"
      check "probe.rb"
      library "date", "bigdecimal"
    end
  STEEP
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
