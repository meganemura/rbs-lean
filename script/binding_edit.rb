# frozen_string_literal: true

# Compare two calls against the same RBS signature and Ruby definition.
# Only literal defaults and arguments are decoded. No project code runs.
require_relative "reader"
require "prism"

module BindingEdit
  module_function

  def literal(node)
    case node
    when Prism::IntegerNode then node.value
    when Prism::NilNode then nil
    when Prism::StringNode
      raise ArgumentError, "expected UTF-8" unless node.unescaped.encoding == Encoding::UTF_8 && node.unescaped.valid_encoding?
      node.unescaped
    else raise ArgumentError, "expected a literal string, integer or nil"
    end
  end

  def slot(formal, param, optional)
    type = Reader.domain(param.type)
    if optional
      { domain: type, default: literal(formal.value) }
    else
      { domain: type }
    end
  end

  def signature(klass, target)
    mt = Reader.method_signature(klass, target.name.to_s)
    f = mt.type
    unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
           !f.rest_positionals && !f.rest_keywords && f.trailing_positionals.empty?
      raise ArgumentError, "expected a non-generic signature without rest, forwarding or block"
    end
    pos = Reader.only(f.required_positionals + f.optional_positionals, "RBS positional")
    key, kw = Reader.only(f.required_keywords.to_a + f.optional_keywords.to_a, "RBS keyword")
    ps = target.parameters
    raise ArgumentError, "expected two Ruby parameters" unless ps && ps.compact_child_nodes.size == 2
    positional, named = ps.compact_child_nodes
    p_opt = f.required_positionals.empty?
    k_opt = f.required_keywords.empty?
    unless positional.is_a?(p_opt ? Prism::OptionalParameterNode : Prism::RequiredParameterNode) &&
           named.is_a?(k_opt ? Prism::OptionalKeywordParameterNode : Prism::RequiredKeywordParameterNode) &&
           named.name == key && positional.name != named.name
      raise ArgumentError, "Ruby and RBS parameter layouts disagree"
    end
    { positional: slot(positional, pos, p_opt), name: key.to_s, keyword: slot(named, kw, k_opt) }
  end

  def actual(node, locals)
    node = node.value if node.is_a?(Prism::ImplicitNode)
    if node.is_a?(Prism::LocalVariableReadNode)
      locals.fetch(node.name)
    else
      literal(node)
    end
  end

  def arguments(body, target)
    nodes = body.body.dup
    call = nodes.pop
    unless call.is_a?(Prism::CallNode) && !call.receiver && !call.block && call.name == target.name
      raise ArgumentError, "expected a direct call to the first method"
    end
    locals = {}
    unless nodes.empty?
      assignment = Reader.only(nodes, "local assignment")
      raise ArgumentError, "expected literal assignment" unless assignment.is_a?(Prism::LocalVariableWriteNode)
      locals[assignment.name] = literal(assignment.value)
    end
    args = (call.arguments&.arguments || []).dup
    result = {}
    if args.last.is_a?(Prism::KeywordHashNode)
      pair = Reader.only(args.pop.elements, "keyword")
      unless pair.is_a?(Prism::AssocNode) && pair.key.is_a?(Prism::SymbolNode) &&
             /\A[a-z_]\w*:\z/.match?(pair.key.slice)
        raise ArgumentError, "expected a literal keyword label"
      end
      result[:keyword] = { name: pair.key.unescaped, value: actual(pair.value, locals) }
    end
    result[:positional] = actual(Reader.only(args, "positional argument"), locals) unless args.empty?
    result
  end

  def parse(text)
    parsed = Prism.parse(text)
    allowed = parsed.comments.empty? ||
              (parsed.comments.size == 1 && text.start_with?("# frozen_string_literal: true\n"))
    raise ArgumentError, "unsupported Ruby" unless parsed.success? && allowed && !parsed.data_loc
    klass = Reader.only(parsed.value.statements.body, "top-level class")
    unless klass.is_a?(Prism::ClassNode) && klass.constant_path.is_a?(Prism::ConstantReadNode) &&
           !klass.superclass && klass.body.is_a?(Prism::StatementsNode) && klass.body.body.size == 2 &&
           klass.body.body.all? { _1.is_a?(Prism::DefNode) && !_1.receiver && _1.body.is_a?(Prism::StatementsNode) }
      raise ArgumentError, "expected one class with a definition and a caller"
    end
    target, caller = klass.body.body
    unless !caller.parameters && caller.name != target.name
      raise ArgumentError, "expected a separate zero-argument caller"
    end
    [klass.constant_path.name.to_s, target, caller]
  end

  def check(before, after, rbs)
    raise ArgumentError, "expected UTF-8" unless [before, after, rbs].all?(&:valid_encoding?)
    owner, target, caller = parse(before)
    other_owner, proposed, client = parse(after)
    unless owner == other_owner && target.slice == proposed.slice && caller.name == client.name
      raise ArgumentError, "expected an unchanged definition, owner and caller name"
    end
    klass = Reader.lookup(Reader.declarations(rbs), RBS::AST::Declarations::Class, owner)
    fn = Reader.method_type(klass, caller.name.to_s)
    raise ArgumentError, "expected zero-argument caller" unless fn.required_positionals.empty?
    request = { id: "#{owner}##{target.name}", **signature(klass, target),
                before: arguments(caller.body, target), after: arguments(client.body, proposed) }
    row = oracle([request], "--binding-edit").first
    status = { [] => "preserved", ["invalid_call"] => "invalid_call", ["bindings"] => "changed" }.fetch(row.fetch("failed"))
    { status:, scope: "bound_values_and_defaults", request:, check: row.except("id"),
      sha256: { before:, after:, rbs: }.transform_values { Digest::SHA256.hexdigest(_1) } }
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/binding_edit.rb BEFORE.rb AFTER.rb SIGNATURE.rbs" unless ARGV.size == 3
  begin
    report = BindingEdit.check(*ARGV.map { File.binread(_1).force_encoding("UTF-8") })
    puts JSON.generate(report)
    exit(report.fetch(:check).fetch("ok") ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
