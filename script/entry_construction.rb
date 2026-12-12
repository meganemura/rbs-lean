# frozen_string_literal: true

# Construction is separate from the instantiation of generic type
# arguments. The source projection never evaluates the supplied text.
require_relative "single_entry"

module EntryConstruction
  module_function

  def project(source)
    base, readers, = SingleEntry.parsed_family(source)
    init = Reader.only(base.body.body.grep(Prism::DefNode), "initializer")
    constructor(init, readers)
  end

  def constructor(init, readers)
    params = init.parameters
    unless params && params.compact_child_nodes == params.keywords &&
           params.keywords.all? { _1.is_a?(Prism::RequiredKeywordParameterNode) } &&
           init.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected required keywords and direct assignments"
    end
    parameters = params.keywords.map(&:name)
    raise ArgumentError, "expected a parameter per reader" unless parameters.sort == readers.sort
    fields = readers.map { :"@#{_1}" }
    writes = init.body.body.map do |node|
      unless node.is_a?(Prism::InstanceVariableWriteNode) && fields.include?(node.name) &&
             node.value.is_a?(Prism::LocalVariableReadNode) && node.value.depth.zero? &&
             parameters.include?(node.value.name)
        raise ArgumentError, "expected assignment from a parameter to a reader field"
      end
      [node.name, node.value.name]
    end
    raise ArgumentError, "uninitialized reader" unless writes.map(&:first).uniq.sort == fields.sort
    { parameters:, readers:, writes: }
  end

  def routes(program)
    requests = program[:parameters].permutation.map.with_index do |keywords, i|
      { id: i.to_s, keywords:, **program }
    end
    answers = oracle(requests, "--keyword-readers")
    sources = Reader.only(answers.map { _1.fetch("sources") }.uniq, "routing across all keyword orders")
    { identity: answers.all? { _1.fetch("ok") }, sources: program[:readers].zip(sources).to_h, orders: answers.size }
  end

  def keywords(mt, parameters)
    f = mt.type
    unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
           f.required_positionals.empty? && f.optional_positionals.empty? && f.trailing_positionals.empty? &&
           !f.rest_positionals && !f.rest_keywords && f.optional_keywords.empty? &&
           f.required_keywords.keys.sort == parameters.sort
      raise ArgumentError, "initializer and Ruby required keywords disagree"
    end
    f.required_keywords.transform_values(&:type)
  end

  def signature(base, program)
    inputs = keywords(Reader.method_signature(base, "initialize"), program[:parameters])
    results = program[:readers].to_h do |name|
      m = Reader.only(base.members.select { Reader.defines?(_1, name.to_s) }, "reader #{name}")
      unless m.is_a?(RBS::AST::Members::AttrReader) && m.kind == :instance && !m.visibility && m.ivar_name.nil?
        raise ArgumentError, "expected a direct default reader"
      end
      [name, m.type]
    end
    { inputs: inputs.transform_values(&:to_s), results: results.transform_values(&:to_s) }
  end

  def contract(definition, name)
    m = definition.methods.fetch(name)
    raise ArgumentError, "unexpected definition owner" unless m.defined_in.to_s == SingleEntry::OWNER
    Reader.only(m.method_types, "inherited #{name}")
  end

  # Exercise the installed gem only. Seed values directly from its
  # stored fields independently of the readers under test.
  def observe(entries, builder, runtime, program)
    klass = entries.first.class
    keys = program[:parameters]
    definition = builder.build_instance(RBS::TypeName.parse("::#{klass.name}"))
    inputs = keywords(contract(definition, :initialize), keys)
    results = keys.to_h { [_1, contract(definition, _1).type.return_type] }
    unless [:initialize, *keys].all? { klass.instance_method(_1).owner == RBS::Environment::SingleEntry }
      raise "unexpected CRuby owner"
    end
    counts = { inputs: 0, constructions: 0, identity: 0, results: 0 }
    entries.each do |entry|
      args = keys.to_h { [_1, entry.instance_variable_get(:"@#{_1}")] }
      keys.each do |k|
        raise "invalid constructor input" unless runtime.value(args[k], inputs[k])
        counts[:inputs] += 1
      end
      keys.permutation do |order|
        instance = klass.new(**order.to_h { [_1, args[_1]] })
        counts[:constructions] += 1
        keys.each do |k|
          v = instance.public_send(k)
          raise "incorrect routing" unless v.equal?(args[k])
          counts[:identity] += 1
          raise "invalid reader output" unless runtime.value(v, results[k])
          counts[:results] += 1
        end
      end
    end
    { inputs: inputs.transform_values(&:to_s), results: results.transform_values(&:to_s), counts: }
  end

  def compare
    env = SingleEntry.environment
    declarations = SingleEntry.requests(env)
    program = project(SingleEntry::SOURCE.read)
    base = env.class_decls.fetch(RBS::TypeName.parse(SingleEntry::OWNER)).primary_decl
    types = signature(base, program)
    builder = RBS::DefinitionBuilder.new(env:)
    runtime = RBS::Test::TypeCheck.new(self_class: Object, builder:, sample_size: nil, unchecked_classes: [])
    entries = SingleEntry::TABLES.flat_map { env.public_send(_1).values }.group_by { "::#{_1.class.name}" }
    owners = declarations.map { _1.fetch(:id).split("#").first }.uniq
    raise "unobserved child" unless entries.keys.sort == owners.sort
    { version: RBS::VERSION, control: SingleEntry::CONTROL.strip, program:, routing: routes(program),
      declared: types, observed: entries.transform_values { observe(_1, builder, runtime, program) } }
  end
end

puts JSON.pretty_generate(EntryConstruction.compare) if $PROGRAM_NAME == __FILE__
