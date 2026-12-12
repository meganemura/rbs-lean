# frozen_string_literal: true

# Project one family from the installed RBS gem. The substitution inputs
# come from the declarations and Ruby ancestry, before building methods.
require "prism"
require "rbs/test"
require "pathname"
require_relative "reader"

module SingleEntry
  module_function

  ROOT = Pathname(Gem.loaded_specs.fetch("rbs").gem_dir)
  SOURCE = ROOT + "lib/rbs/environment.rb"
  SIGNATURE = ROOT + "sig/environment.rbs"
  PREFIX = "::RBS::Environment::"
  OWNER = "#{PREFIX}SingleEntry"
  MEMBERS = %i[name decl].freeze
  TABLES = %i[interface_decls type_alias_decls constant_decls global_decls class_alias_decls].freeze
  # The default environment has class aliases but no module alias.
  CONTROL = "module SingleEntryControl = RBS\n"

  def environment(signatures: ROOT + "sig")
    loader = RBS::EnvironmentLoader.new
    loader.add(path: signatures)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "control.rbs"
      path.write(CONTROL)
      loader.add(path:)
      RBS::Environment.from_loader(loader).resolve_type_names
    end
  end

  def parsed_family(text)
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid environment.rb" unless parsed.success?
    mod = Reader.only(parsed.value.statements.body, "module")
    unless mod.is_a?(Prism::ModuleNode) && mod.constant_path.slice == "RBS" && mod.body
      raise ArgumentError, "expected module RBS"
    end
    env = Reader.only(mod.body.body, "class")
    unless env.is_a?(Prism::ClassNode) && env.constant_path.slice == "Environment" && env.body
      raise ArgumentError, "expected class Environment"
    end
    classes = env.body.body.grep(Prism::ClassNode)
    names = classes.map { _1.constant_path.slice }
    raise ArgumentError, "duplicate class" unless names.uniq == names
    base = Reader.only(classes.select { _1.constant_path.slice == "SingleEntry" }, "SingleEntry")
    raise ArgumentError, "unexpected SingleEntry" if base.superclass || !base.body
    members = base.body.body.filter_map do |node|
      next if node.is_a?(Prism::DefNode) && node.name == :initialize && !node.receiver
      unless node.is_a?(Prism::CallNode) && !node.receiver && !node.block && node.name == :attr_reader
        raise ArgumentError, "expected attr_reader"
      end
      arg = Reader.only(node.arguments&.arguments, "reader argument")
      raise ArgumentError, "expected symbol" unless arg.is_a?(Prism::SymbolNode)
      arg.unescaped.to_sym
    end
    unless members.sort == %i[context decl name]
      raise ArgumentError, "expected exactly the three SingleEntry readers"
    end
    receivers = (classes - [base]).map do |node|
      unless node.constant_path.is_a?(Prism::ConstantReadNode) && node.superclass&.slice == "SingleEntry" && !node.body
        raise ArgumentError, "expected a direct empty subclass"
      end
      "#{PREFIX}#{node.constant_path.slice}"
    end.sort
    [base, members, receivers]
  end

  def ruby_family(text)
    parsed_family(text).last
  end

  def requests(env, ruby: SOURCE.read, signature: SIGNATURE)
    receivers = ruby_family(ruby)
    decls = env.class_decls.values.filter_map do |entry|
      d = entry.primary_decl
      next unless d.is_a?(RBS::AST::Declarations::Class) &&
                  (d.name.to_s == OWNER || d.super_class&.name&.to_s == OWNER)
      unless entry.context_decls.one? && d.location.buffer.name.to_s == signature.to_s
        raise ArgumentError, "unexpected or reopened class"
      end
      d
    end
    base = Reader.only(decls.select { _1.name.to_s == OWNER }, "generic RBS owner")
    children = (decls - [base]).sort_by { _1.name.to_s }
    unless children.map { _1.name.to_s } == receivers && !children.empty?
      raise ArgumentError, "Ruby and RBS inventories differ"
    end
    parameters = base.type_params.map { _1.name.to_s }
    children.flat_map do |child|
      parent = child.super_class
      unless child.members.empty? && child.type_params.empty? && parent.args.size == parameters.size
        raise ArgumentError, "expected a concrete, empty child with matching arity"
      end
      MEMBERS.map do |member|
        reader = Reader.only(base.members.select { Reader.defines?(_1, member.to_s) }, member)
        unless reader.is_a?(RBS::AST::Members::AttrReader) && reader.kind == :instance &&
               !reader.visibility && reader.type.is_a?(RBS::Types::Variable)
          raise ArgumentError, "expected a reader returning a type variable"
        end
        { id: "#{child.name}##{member}", owner: base.name.to_s, parent: parent.name.to_s,
          parameters:, result: reader.type.name.to_s, arguments: parent.args.map(&:to_s) }
      end
    end
  end

  def compare
    env = environment
    queries = requests(env)
    answers = oracle(queries, "--generic-reader")
    builder = RBS::DefinitionBuilder.new(env:)
    runtime = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    entries = TABLES.flat_map { env.public_send(_1).values }.group_by { "::#{_1.class.name}" }
    rows = answers.map do |row|
      receiver, name = row.fetch("id").split("#")
      values = entries.fetch(receiver)
      klass = values.first.class
      definition = builder.build_instance(RBS::TypeName.parse(receiver)).methods.fetch(name.to_sym)
      mt = Reader.only(definition.method_types, "instantiated method type")
      type = mt.type.return_type
      owner = "::#{klass.instance_method(name).owner.name}"
      unless row.fetch("ok") && owner == row.fetch("owner") && owner == definition.defined_in.to_s &&
             type.to_s == row.fetch("type") && values.all? { |v| runtime.value(v.public_send(name), type) }
        raise ArgumentError, "disagreement for #{row.fetch('id')}"
      end
      row.merge("observations" => values.size)
    end
    { version: RBS::VERSION, ruby_sha256: Digest::SHA256.file(SOURCE).hexdigest,
      rbs_sha256: Digest::SHA256.file(SIGNATURE).hexdigest, control: CONTROL.strip, readers: rows }
  end
end

puts JSON.pretty_generate(SingleEntry.compare) if $PROGRAM_NAME == __FILE__
