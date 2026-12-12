# frozen_string_literal: true

require_relative "../../script/safe_navigation"

builder = RBS::DefinitionBuilder
path = builder.instance_method(:define_method).source_location.first
original = File.read(path)
site = "self_type_methods&.fetch(original.old_name, nil)"
edited = original.sub(site, "self_type_methods&.fetch((begin; guarded_name = original.old_name; guarded_name; end), nil)")
proof = SafeNavigation.render(original, edited)
ArithmeticCertificate.replay(proof)

[
  edited.sub("guarded_name; end", "original.new_name; end"),
  edited.gsub(/\bguarded_name\b/, "methods"),
  edited.sub("end), nil)", "end), original)"),
  original.sub("original_method = methods[original.old_name]", "guarded_name = original.old_name\n        original_method = methods[original.old_name]")
          .sub(site, "self_type_methods&.fetch(guarded_name, nil)")
].each do |mutant|
  abort "mutation did not change the guarded lookup" if mutant == edited
  SafeNavigation.render(original, mutant)
  abort "accepted a changed guarded lookup"
rescue ArgumentError
  next
end

method = Prism.parse(edited).value.breadth_first_search do |node|
  node.is_a?(Prism::DefNode) && node.name == :define_method
end
variant = RBS.module_eval(<<~RUBY, __FILE__, __LINE__)
  ::Class.new(DefinitionBuilder) do
    #{method.slice}
  end
RUBY

Dir.mktmpdir("rbs-guarded-alias") do |dir|
  left, right, evidence = %w[before.rb after.rb proof.lean].map { File.join(dir, _1) }
  File.write(left, original)
  File.write(right, edited)
  cli = [Gem.ruby, File.expand_path("../../script/safe_navigation.rb", __dir__)]
  issued, status = Open3.capture2e(*cli, "issue", left, right)
  abort issued unless status.success? && issued == proof
  File.write(evidence, issued)
  output, status = Open3.capture2e(*cli, "verify", left, right, evidence)
  abort output unless status.success? && JSON.parse(output).fetch("scope") == "guarded_alias_argument"
  File.write(evidence, proof + "\n")
  output, status = Open3.capture2e(*cli, "verify", left, right, evidence)
  abort output unless status.exitstatus == 1 && JSON.parse(output).fetch("status") == "mismatch"

  sig = File.join(dir, "sig")
  Dir.mkdir(sig)
  File.write(File.join(sig, "example.rbs"), <<~RBS)
    interface _Named
      def label: () -> String
    end
    module Aliases : _Named
      alias title label
    end
    class Report
      include Aliases
      def label: () -> String
    end
    class Missing
      alias title absent
    end
  RBS
  loader = RBS::EnvironmentLoader.new
  loader.add(path: Pathname(sig))
  env = RBS::Environment.from_loader(loader).resolve_type_names
  observations = [builder, variant].map do |klass|
    instance = klass.new(env:)
    resolved = instance.build_instance(RBS::TypeName.parse("::Report"))
    title = resolved.methods.fetch(:title).method_types.map(&:to_s)
    begin
      instance.build_instance(RBS::TypeName.parse("::Missing"))
      abort "expected a missing alias error"
    rescue RBS::UnknownMethodAliasError => error
      [title, error.class, error.message]
    end
  end
  abort observations.inspect unless observations.uniq.one? && observations.first.first == ["() -> ::String"]
end
puts "Verified the real guarded alias lookup and rejected four source mutations and an altered proof."
