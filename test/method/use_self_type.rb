# frozen_string_literal: true

require_relative "../../script/validate_use"

def self_type_source(order, state, argument = "Gone")
  head, = UseMapCheck.fixture(order, state).split("class Kept\n", 2)
  head + <<~RBS
    interface _HasValue[T]
      def value: () -> T?
    end

    module Kept : _HasValue[#{argument}]
    end
  RBS
end

def resolved_self_type(text, owner = "::Kept")
  env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new)
  env.add_source(RBS::Source::RBS.new(*RBS::Parser.parse_signature(text)))
  resolved = env.resolve_type_names
  kept = resolved.class_decls.fetch(RBS::TypeName.parse(owner)).primary_decl
  self_type, extra = kept.self_types
  abort "unexpected self type" unless self_type && !extra
  [self_type, resolved]
end

def resolved_argument(text)
  self_type, resolved = resolved_self_type(text)
  abort "unexpected interface" unless self_type.name.to_s == "::_HasValue"
  argument, extra = self_type.args
  abort "unexpected argument" unless argument.is_a?(RBS::Types::ClassInstance) && argument.args.empty? && !extra
  [argument.name.to_s, resolved.class_decls.key?(argument.name)]
end

expected = {
  wildcard: %w[::Lib::Gone ::Gone],
  early_alias: %w[::Lib::Gone ::Lib::Other],
  late_alias: %w[::Lib::Other ::Lib::Other],
  explicit: %w[::Lib::Gone ::Lib::Gone],
  plain: %w[::Gone ::Gone]
}

rows = expected.to_h do |order, paths|
  cases = [:both, :sibling].to_h do |state|
    source = self_type_source(order, state)
    # Same directives, inventory and top-level lexical owner as the
    # existing method-result fixture. Observe the self type independently.
    projection = UseMapCheck.read(UseMapCheck.fixture(order, state))
    actual, declared = resolved_argument(source)
    want = state == :both ? paths.first : paths.last
    abort [order, state, actual, want].inspect unless actual == want && actual == projection[:selected]
    abort "unchecked existence" unless (declared ? actual : nil) == projection[:target]
    if order == :wildcard
      abort "unexpected rbs validate result" unless ValidateUse.validate(source) == :ok
    end
    [state, projection.merge(target: declared ? actual : nil)]
  end
  [order, cases]
end

[:both, :sibling].each do |state|
  abort "changed absolute argument" unless resolved_argument(self_type_source(:wildcard, state, "::Gone")) == ["::Gone", true]
end

# The name of a module's own self type can resolve inside the module.
outer = <<~RBS
  module Lib
    module Gone
    end
    module Kept : Gone
      module Gone
      end
    end
  end
RBS
inner = outer.sub("  module Gone\n  end\n", "")
[outer, inner].each do |source|
  lexical, = resolved_self_type(source, "::Lib::Kept")
  abort "resolved outside the module" unless lexical.name.to_s == "::Lib::Kept::Gone"
end

Dir.mktmpdir do |dir|
  proof = File.join(dir, "UseSelfType.lean")
  File.write(proof, UseMapCheck.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", proof)
  abort out + err unless status.success?
end

puts "RBS #{RBS::VERSION}: checked ten self-type arguments, an absolute name and module scope. Both wildcard endpoints passed rbs validate."
