# frozen_string_literal: true

# Compare static argument passing with both the snapshot and shared contracts.
require_relative "tuples"
require "scarp"
require "fileutils"

types = ["[Integer]", "[String]", "[]", "[Integer?]", "[1]", "[Integer | String]",
         "[Integer, String]", "[Integer, String?]", '[1, "tea"]', "[Integer, Integer]",
         "[String, Integer]", "[String, String, String]"]
cases = matrix(types, "t")
read = Tuples.check(cases.map { _1.merge(access: "read") })
shared = Tuples.check(cases.map { _1.merge(access: "shared") })
rejected = run_steep(cases, render: ->(s) { s }, control: "t1to0", scarp: true)
writes = []
cases.zip(read, shared).each do |c, r, w|
  abort "static change: #{c} #{r}" unless r.fetch("ok") == !rejected.include?(c[:id])
  unless r.fetch("ok")
    abort "bad read: #{c}" unless r == w && r["runtime"] == { source: true, target: false }
    next
  end
  next if w.fetch("ok")
  expected = { before: { source: true, target: true }, after: { source: false, target: true } }
  abort "bad mutation: #{c} #{w}" unless w["failed"] == ["write"] && w["runtime"] == expected
  writes << c
end
puts "#{cases.size} tuple comparisons, #{rejected.size} read failures, #{writes.size} alias hazards."
abort "tuple corpus changed" unless [cases.size, rejected.size, writes.size] == [144, 123, 9]
["Integer", "Array[Integer]", "[nil]", "[Integer, untyped]", "[[String]]", "[String] invalid"].each do |type|
  Tuples.encode(Scalars.parse(type))
  abort "unexpected tuple #{type}"
rescue ArgumentError, RBS::ParsingError
  next
end

# Read the two actual parameter annotations and execute their exact Lean
# witness after both static checkers have accepted the same Ruby and RBS.
fixture = File.expand_path("../test/tuple", __dir__)
decl = RBS::Parser.parse_signature(File.read("#{fixture}/cart.rbs")).last.fetch(0)
params = decl.members.to_h do |m|
  [m.name, m.overloads.fetch(0).method_type.type.required_positionals.fetch(0).type.to_s]
end
request = { id: "cart", source: params.fetch(:total), target: params.fetch(:change), access: "shared" }
row = Tuples.check([request]).first
abort row.inspect unless row.fetch("failed") == ["write"]
Dir.mktmpdir("tuple") do |dir|
  Dir.mkdir("#{dir}/sig")
  FileUtils.cp("#{fixture}/cart.rb", dir)
  FileUtils.cp("#{fixture}/cart.rbs", "#{dir}/sig")
  File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'cart.rb'\nend\n")
  commands = [[Gem.ruby, Gem.bin_path("steep", "steep"), "check", "-j1"],
              [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]]
  commands.each do |command|
    output, status = Open3.capture2e(*command, chdir: dir)
    abort output unless status.success?
  end
  [[], ["--hook"]].each do |args|
    report, status = Open3.capture2e(Gem.ruby, "#{fixture}/replay.rb", *args, chdir: dir,
                                     stdin_data: JSON.generate(row.fetch("witness")))
    abort report unless status.success?
    puts report
  end
end

# Use the installed declaration and perform an allowed write on a fresh
# array returned by CRuby. Each target differs at a nonzero position.
examples = [
  ["Integer", :gcdlcm, "[Integer, Integer?]", 1, 12.gcdlcm(8)],
  ["String", :partition, "[String, String, String | Integer]", 2, "a-b".partition("-")]
]
examples.each do |owner, name, target, index, actual|
  path = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT.join("#{owner.downcase}.rbs")
  decl = Reader.only(RBS::Parser.parse_signature(File.read(path)).last, owner)
  abort owner unless decl.name.to_s == owner
  # Compare a directly declared core method, without resolving mixins.
  method = Reader.only(decl.members.select { |m| Reader.defines?(m, name.to_s) }, name)
  abort owner unless method.is_a?(RBS::AST::Members::MethodDefinition) && method.kind == :instance &&
                     !method.overloading? && Object.const_get(owner).instance_method(name).owner.name == owner
  source = Reader.only(method.overloads, name).method_type.type.return_type
  request = { id: name.to_s, source: source.to_s, target:, access: "shared" }
  result = Tuples.check([request]).first
  w = result.fetch("witness")
  abort result.inspect unless result["failed"] == ["write"] && w.fetch("index") == index
  env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
  runtime = RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                                     sample_size: nil, unchecked_classes: [])
  allowed = Scalars.parse(target)
  abort name.to_s unless runtime.value(actual, source) && runtime.value(actual, allowed)
  actual[index] = w.fetch("value")
  abort name.to_s if runtime.value(actual, source) || !runtime.value(actual, allowed)
  puts "#{owner}##{name}: write at #{index} broke the original return type."
end
