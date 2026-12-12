# frozen_string_literal: true

# Identify the argument and consumer of a nested call without consulting
# the inferred type or diagnostic of either call. No application code runs.
require_relative "static_call"
require "prism"
require_relative "origins"

module NestedCall
  module_function

  def span(node)
    [node.location.start_character_offset, node.location.end_character_offset]
  end

  def type_span(type)
    [type.location.start_pos, type.location.end_pos]
  end

  def body(node)
    raise ArgumentError, "expected a statement list" unless node.is_a?(Prism::StatementsNode)
    node.body
  end

  def client(source)
    parsed = Prism.parse(source)
    unless parsed.success? && parsed.comments.empty? && !parsed.data_loc
      raise ArgumentError, "expected plain Ruby without annotations"
    end
    klass = Reader.only(body(parsed.value.statements), "class")
    unless klass.is_a?(Prism::ClassNode) && klass.constant_path.is_a?(Prism::ConstantReadNode) && !klass.superclass
      raise ArgumentError, "expected a top-level class"
    end
    method = Reader.only(body(klass.body), "method")
    unless method.is_a?(Prism::DefNode) && !method.receiver && method.parameters &&
           method.parameters.compact_child_nodes == method.parameters.requireds &&
           method.parameters.requireds.all? { _1.is_a?(Prism::RequiredParameterNode) }
      raise ArgumentError, "expected ordinary positional parameters"
    end
    params = method.parameters.requireds.map(&:name)
    raise ArgumentError, "expected distinct parameters" unless params.uniq == params && params.size >= 2
    [klass.constant_path.name.to_s, method.name.to_s, params, body(method.body)]
  end

  def unary(node)
    unless node.is_a?(Prism::CallNode) && node.call_operator == "." && !node.block &&
           /\A[a-z_]\w*\z/.match?(node.name.to_s) &&
           node.receiver.is_a?(Prism::LocalVariableReadNode) && node.receiver.depth.zero?
      raise ArgumentError, "expected a direct call on a local"
    end
    Reader.only(node.arguments&.arguments, "call argument")
  end

  # Lean computes the original parameter position at this program point.
  def call(node, index, types)
    type = types.fetch(index).type
    unless type.is_a?(RBS::Types::ClassInstance) && type.args.empty? && /\A::[A-Z]\w*\z/.match?(type.name.to_s)
      raise ArgumentError, "expected an absolute, top-level receiver type"
    end
    owner = type.name.to_s.delete_prefix("::")
    { receiver: node.receiver.name.to_s, position: index, receiver_type_span: type_span(type),
      selector: "#{owner}##{node.name}", span: span(node) }
  end

  # The entire nested call is absent here. The only expression before
  # the cursor is the one literal assignment. There are no target RBS
  # declarations, Steepfile or unchecked source strings in this project.
  def isolated_type(number)
    require "steep"
    Dir.mktmpdir("neutral") do |dir|
      path = Pathname(dir) + "Steepfile"
      project = Steep::Project.new(steepfile_path: path)
      Steep::Project::DSL.parse(project, "target :app do\n  check 'neutral.rb'\nend\n", filename: path.to_s)
      service = Steep::Services::TypeCheckService.new(project: project)
      service.update(changes: {})
      types = service.signature_services.fetch(:app).current_subtyping or raise ArgumentError, "no typing context"
      factory = types.factory
      source = Steep::Source.parse("key = #{number}\nnil\n", path: Pathname("neutral.rb"), factory:)
      resolver = RBS::Resolver::ConstantResolver.new(builder: factory.definition_builder)
      typing = Steep::Services::TypeCheckService.type_check(
        source:, subtyping: types, constant_resolver: resolver, cursor: source.buffer.loc_to_pos([2, 0])
      )
      env = typing.cursor_context.context&.type_env
      type = env&.local_variable_types&.dig(:key, 0)&.to_s
      raise ArgumentError, "missing or unsupported isolated local" unless type == "::Integer"
      type
    end
  end

  def argument(prefix, arg, params)
    if prefix.empty?
      literal = arg
    else
      binding = Reader.only(prefix, "assignment")
      unless binding.is_a?(Prism::LocalVariableWriteNode) && !params.include?(binding.name) &&
             arg.is_a?(Prism::LocalVariableReadNode) && arg.name == binding.name
        raise ArgumentError, "expected one fresh local read after a direct assignment"
      end
      literal = binding.value
    end
    unless literal.is_a?(Prism::IntegerNode) && /\A(?:0|[1-9][0-9]*)\z/.match?(literal.slice)
      raise ArgumentError, "expected a nonnegative decimal integer"
    end
    origin, type = prefix.empty? ? ["literal", literal.value.to_s] : ["isolated_local", isolated_type(literal.value)]
    { origin:, type:, span: span(arg), literal_span: span(literal) }
  end

  def check(source, signature)
    raise ArgumentError, "expected UTF-8" unless source.valid_encoding? && signature.valid_encoding?
    owner, method, params, statements = client(source)
    declarations = Reader.declarations(signature)
    klass = Reader.lookup(declarations, RBS::AST::Declarations::Class, owner)
    function = Reader.method_type(klass, method)
    types = function.required_positionals
    unless types.size == params.size && function.return_type.is_a?(RBS::Types::Bases::Void)
      raise ArgumentError, "expected corresponding parameters and a void client"
    end
    outer = statements.last
    inner = unary(outer)
    arg = unary(inner)
    prefix = statements[0...-1]
    # A literal binding is allowed only after all copies. No prior or
    # subsequent statement can change it or use it as a receiver.
    binding = arg.is_a?(Prism::LocalVariableReadNode) ? prefix.pop(1) : []
    copies = Origins.copies(prefix)
    reads = [outer.receiver.name, inner.receiver.name]
    positions = Origins.positions(params, copies, reads)
    sink = call(outer, positions.fetch(0), types)
    producer = call(inner, positions.fetch(1), types)
    raise ArgumentError, "expected distinct receiver parameters" if producer[:position] == sink[:position]
    type = Reader.parameter(declarations, *Reader.selector(sink.fetch(:selector)))
    Reader.domain(type)
    input = argument(binding, arg, params + copies.flatten)
    report = StaticCall.check(producer.fetch(:selector), signature, input.fetch(:type), type.location.source)
    report.merge(source_sha256: Digest::SHA256.hexdigest(source), client: "#{owner}##{method}",
                 parameters: params, copies:, producer:, sink: sink.merge(parameter_span: type_span(type)), input:)
  end

  # Only local reference flow may change. Keep the message names, argument
  # expression kind and decimal value fixed, even for an isolated local.
  def shape(source, report)
    input = report.fetch(:input)
    first, last = input.fetch(:literal_span)
    messages = report.values_at(:sink, :producer).map { _1.fetch(:selector).split("#").last }
    [report.fetch(:client), report.fetch(:parameters), messages, input.fetch(:origin), source[first...last]]
  end

  def program(report)
    { copies: report.fetch(:copies), reads: report.values_at(:sink, :producer).map { _1.fetch(:receiver) } }
  end

  def edit(original, proposed, signature)
    before = check(original, signature)
    after = check(proposed, signature)
    unless shape(original, before) == shape(proposed, after)
      raise ArgumentError, "expected unchanged parameters, messages and integer argument"
    end
    request = { id: "receivers", parameters: before.fetch(:parameters),
                before: program(before), after: program(after) }
    row = oracle([request], "--origin-edit").first
    raise ArgumentError, "unbound local variable" if row.fetch("failed") == ["unbound"]
    { scope: "ordered_receiver_origins", status: row.fetch("ok") ? "preserved" : "changed",
      check: row.except("id"), before:, after: }
  end
end

if $PROGRAM_NAME == __FILE__
  edit = ARGV.shift if ARGV.first == "--edit"
  unless ARGV.size == (edit ? 3 : 2)
    abort "Usage: ruby script/nested_call.rb SOURCE.rb SIGNATURE.rbs\n" \
          "       ruby script/nested_call.rb --edit ORIGINAL.rb PROPOSED.rb SIGNATURE.rbs"
  end
  begin
    files = ARGV.map { File.binread(_1).force_encoding("UTF-8") }
    report = edit ? NestedCall.edit(*files) : NestedCall.check(*files)
    puts JSON.generate(report)
    exit(report.fetch(:check).fetch("ok") ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
