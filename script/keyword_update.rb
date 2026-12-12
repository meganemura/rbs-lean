# frozen_string_literal: true

require_relative "entry_construction"

# Scope is one installed declaration class. Only the update method may
# vary. Execution of a fixed mutation is confined to the regression test.
module KeywordUpdate
  module_function

  DECL = RBS::AST::Declarations::Class
  OWNER = "::#{DECL.name}"
  SOURCE = (SingleEntry::ROOT + "lib/rbs/ast/declarations.rb").read.freeze

  def declarations(text, name: "Class")
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    body = parsed.value.statements.body
    %w[RBS AST Declarations].each do |mod_name|
      mod = Reader.only(body, mod_name)
      raise ArgumentError, "unexpected module" unless mod.is_a?(Prism::ModuleNode) && mod.constant_path.slice == mod_name
      body = mod.body.body
    end
    decl = Reader.only(body.grep(Prism::ClassNode).select { _1.constant_path.slice == name }, name)
    defs = decl.body.body.grep(Prism::DefNode)
    update = Reader.only(defs.select { _1.name == :update }, "update method")
    init = Reader.only(defs.select { _1.name == :initialize }, "initializer")
    readers = decl.body.body.grep(Prism::CallNode).filter_map do |node|
      next unless node.name == :attr_reader
      arg = Reader.only(node.arguments.arguments, "reader argument")
      raise ArgumentError, "expected a symbol" unless arg.is_a?(Prism::SymbolNode)
      arg.unescaped.to_sym
    end
    [update, init, readers]
  end

  def old_key(node, keys)
    unless node.is_a?(Prism::CallNode) && keys.include?(node.name) && node.slice == "self.#{node.name}"
      raise ArgumentError, "expected direct reader"
    end
    node.name
  end

  def project(text, name: "Class")
    update, init, keys = declarations(text, name:)
    original = declarations(SOURCE, name:).first
    span = update.location
    masked = text.byteslice(0...span.start_offset) + original.slice + text.byteslice(span.end_offset..)
    raise ArgumentError, "unexpected change outside update" unless masked == SOURCE
    params = update.parameters
    unless !update.receiver && params && params.compact_child_nodes == params.keywords &&
           params.keywords.all? { _1.is_a?(Prism::OptionalKeywordParameterNode) } &&
           params.keywords.map(&:name).sort == keys.sort && update.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected one optional keyword per reader"
    end
    defaults = params.keywords.to_h { |kw| [kw.name, old_key(kw.value, keys)] }
    call = Reader.only(update.body.body, "constructor call")
    unless call.is_a?(Prism::CallNode) && call.name == :new && call.receiver&.slice == "self.class" &&
           call.call_operator_loc&.slice == "." && !call.block && call.arguments
      raise ArgumentError, "expected self.class.new"
    end
    args = Reader.only(call.arguments.arguments, "keyword arguments")
    raise ArgumentError, "expected keyword arguments" unless args.is_a?(Prism::KeywordHashNode)
    entries = args.elements.map do |item|
      unless item.is_a?(Prism::AssocNode) && item.key.is_a?(Prism::SymbolNode)
        raise ArgumentError, "expected literal keyword"
      end
      v = item.value
      source = if v.is_a?(Prism::LocalVariableReadNode) && v.depth.zero? && keys.include?(v.name)
                 ["local", v.name]
               else
                 ["old", old_key(v, keys)]
               end
      [item.key.unescaped.to_sym, source]
    end
    raise ArgumentError, "constructor keyword mismatch" unless entries.map(&:first).sort == keys.sort
    { constructor: EntryConstruction.constructor(init, keys), defaults:, forward: entries.to_h }
  end

  def contracts(keys, klass: DECL)
    owner = "::#{klass.name}"
    loader = RBS::EnvironmentLoader.new
    loader.add(library: "json") # _ToJson mixed into Declarations::Class
    loader.add(path: SingleEntry::ROOT + "sig")
    builder = RBS::DefinitionBuilder.new(env: RBS::Environment.from_loader(loader).resolve_type_names)
    definition = builder.build_instance(RBS::TypeName.parse(owner))
    methods = [:initialize, :update, *keys].to_h do |k|
      m = definition.methods.fetch(k)
      raise "unexpected owner for #{k}" unless m.defined_in.to_s == owner && klass.instance_method(k).owner == klass
      [k, Reader.only(m.method_types, k.to_s)]
    end
    required = EntryConstruction.keywords(methods.fetch(:initialize), keys)
    mt = methods.fetch(:update)
    f = mt.type
    unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
           f.required_positionals.empty? && f.optional_positionals.empty? && f.trailing_positionals.empty? &&
           !f.rest_positionals && !f.rest_keywords && f.required_keywords.empty? && f.return_type.to_s == owner &&
           f.optional_keywords.transform_values(&:type) == required &&
           keys.to_h { [_1, methods.fetch(_1).type.return_type] } == required
      raise "expected matching update, constructor and reader contracts"
    end
    checker = RBS::Test::TypeCheck.new(self_class: klass, builder:, sample_size: nil, unchecked_classes: [])
    [checker, required, f.return_type]
  end

  def fixture
    old = RBS::Parser.parse_signature("# Old\nclass Old[A] < String\n  def f: () -> void\nend\n").last.first
    replacement = RBS::Parser.parse_signature("class New[B]\n  def g: () -> void\nend\n").last.first
    [old, replacement]
  end

  def calls(program)
    keys = program.fetch(:constructor).fetch(:readers)
    cases = (0..keys.size).flat_map { keys.combination(_1).to_a }.map.with_index do |supplied, i|
      { id: i.to_s, supplied:, **program }
    end
    cases.zip(oracle(cases, "--keyword-update"))
  end

  def observe(receiver, incoming, program, contracts)
    checker, types, result_type = contracts
    keys = program[:constructor][:readers]
    old = keys.to_h { [_1, receiver.public_send(_1)] }
    unless keys.all? { |k| !old[k].equal?(incoming.fetch(k)) && checker.value(old[k], types[k]) &&
                          checker.value(incoming[k], types[k]) }
      raise "expected distinct, admitted inputs"
    end
    failures = []
    universals = calls(program).map do |req, row|
      args = incoming.slice(*req[:supplied].reverse)
      result = receiver.update(**args)
      raise "unexpected update result" unless checker.value(result, result_type) && !result.equal?(receiver)
      raise "old field replaced" unless keys.all? { receiver.public_send(_1).equal?(old[_1]) }
      actual = keys.map do |k|
        value = result.public_send(k)
        raise "wrong result type" unless checker.value(value, types.fetch(k))
        value
      end
      origins = row.fetch("sources").map do |kind, key|
        { "old" => old, "supplied" => args }.fetch(kind).fetch(key.to_sym)
      end
      raise "wrong predicted source" unless actual.zip(origins).all? { |v, source| v.equal?(source) }
      replaced = old.merge(args)
      ok = keys.zip(actual).all? { |k, v| v.equal?(replaced[k]) }
      raise "wrong verdict" unless row["ok"] == ok
      yield args, result if block_given?
      failures << req[:supplied] unless ok
      row.fetch("universal")
    end
    unless universals.uniq == [failures.empty?]
      raise "extreme cases disagree with enumeration"
    end
    { calls: universals.length, reads: keys.length * universals.length, failures: }
  end

  def compare
    program = project(SOURCE)
    keys = program[:constructor][:readers]
    old, replacement = fixture
    incoming = keys.to_h { [_1, replacement.public_send(_1)] }.merge(location: nil)
    { version: RBS::VERSION, owner: OWNER, program:, **observe(old, incoming, program, contracts(keys)) }
  end
end

puts JSON.pretty_generate(KeywordUpdate.compare) if $PROGRAM_NAME == __FILE__
