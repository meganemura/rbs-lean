# frozen_string_literal: true

# Both static checks use the same source as the Rails reproduction.
# A second run changes only how the key is passed to the writer.
require "fileutils"
require "open3"
require "tmpdir"
require "yaml"
require "scarp"
require "rbs"

def members(text, owner)
  decls = RBS::Parser.parse_signature(text).last
  matches = decls.select { |d| d.name.to_s == owner }
  abort "expected one #{owner}" unless matches.size == 1
  matches.first.members.grep(RBS::AST::Members::MethodDefinition)
end

# Rebuild the signatures in the same environment as the Railscan unit
# tests. The committed tree also names mixins from the Rails collection
# which are absent from the standalone stub. Only use trusted checkouts.
def generate_shop(checkout, dir)
  checkout = File.realpath(checkout)
  require File.join(checkout, "lib/railscan")
  root = File.join(checkout, "test/fixture/shop")
  stub = File.join(checkout, "test/support/rails.rbs")
  loader = RBS::EnvironmentLoader.new
  %w[date bigdecimal].each { loader.add(library: _1, version: nil) }
  loader.add(path: Pathname(stub))
  facts = Railscan::Facts.load(File.join(root, ".railscan/facts.json"))
  declared = Railscan::Declarations.read(root, [loader])
  outlines = Railscan::Workspace.new(root).outlines(facts, Railscan::Project.open(root).checked_files)
  Railscan::Declarations.app_files(root).each do |path|
    FileUtils.mkdir_p(File.dirname(File.join(dir, path)))
    FileUtils.cp(File.join(root, path), File.join(dir, path))
  end
  FileUtils.cp(stub, File.join(dir, "sig/rails.rbs"))
  signatures = Railscan::Signatures.of(facts, declared, outlines)
  signatures.each do |path, text|
    file = File.join(dir, "sig/railscan", path)
    FileUtils.mkdir_p(File.dirname(file))
    File.write(file, text)
  end
  signatures.fetch("order.rbs")
end

def contract(group, name)
  methods = group.select { |m| m.name == name }
  abort "expected a single definition of #{name}" unless methods.size == 1 && methods.first.kind == :instance
  methods.first.overloads.map { |o| o.method_type.to_s }
end

signature = File.join(__dir__, "probe.rbs")
checkout = ARGV.first if ARGV.size == 1 && File.directory?(ARGV.first)
if ARGV.size == 1
  generated = checkout ? File.join(checkout, "test/fixture/shop/sig/railscan/order.rbs") : ARGV.first
  original = members(File.read(generated), "::Order::_Record")
  # The two pinned shop revisions differ by exactly one optional Rails
  # keyword in this projection. Compare every overload in order.
  legacy = File.read(signature)
  current = legacy.sub("?remark: ::String?)", "?remark: ::String?, ?touch: untyped)")
  abort "missing update_columns variant" if current == legacy
  %i[status update_columns].each do |name|
    actual, *expected = [original, members(legacy, "Order"), members(current, "Order")].map do |group|
      contract(group, name)
    end
    abort "generated #{name} signature changed" unless expected.include?(actual)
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
    rebuilt = members(generate_shop(checkout, dir), "::Order::_Record")
    %i[status update_columns].each do |name|
      abort "regenerated #{name} changed" unless contract(rebuilt, name) == contract(original, name)
    end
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
