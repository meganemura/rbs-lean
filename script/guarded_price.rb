# frozen_string_literal: true

# Extract a guarded Integer use and every supplied direct implementation.
# Runtime dispatch coverage outside these inputs remains an assumption.
require_relative "piecewise"
require_relative "nested_call"

module GuardedPrice
  module_function

  INTEGER = { required: true, nullable: false, type: ["Integer"] }.freeze
  CLASS = RBS::AST::Declarations::Class

  def client(source, signature)
    owner, name, params, body = NestedCall.client(source)
    decls = Reader.declarations(signature)
    klass = Reader.lookup(decls, CLASS, owner)
    f = Reader.method_type(klass, name)
    types = f.required_positionals
    unless decls.one? && !klass.super_class && params.size == 2 && types.size == 2 &&
           Reader.domain(f.return_type) == INTEGER && body.size == 2
      raise ArgumentError, "expected one caller with two parameters, guard and Integer result"
    end
    early, use = body
    unless use.is_a?(Prism::CallNode) && use.call_operator == "." && use.name == :bit_length &&
           !use.arguments && !use.block
      raise ArgumentError, "expected Integer#bit_length"
    end
    call = use.receiver
    arg = NestedCall.unary(call)
    unless arg.is_a?(Prism::LocalVariableReadNode) && arg.depth.zero? &&
           params.sort == [arg.name, call.receiver.name].sort
      raise ArgumentError, "expected the two separate parameters as argument and receiver"
    end
    position = params.index(arg.name)
    raise ArgumentError, "expected Integer argument" unless Reader.domain(types[position].type) == INTEGER
    guard = Piecewise.guard(early, arg.name)
    raise ArgumentError, "expected early return 0" unless guard.fetch(:result) == 0
    { caller: "#{owner}##{name}", guard: guard.fetch(:test), guard_span: NestedCall.span(early),
      amount: { name: arg.name, position:, span: NestedCall.span(arg), type_span: NestedCall.type_span(types[position].type) },
      call: NestedCall.call(call, params.index(call.receiver.name), types) }
  end

  def implementations(selector, source, signature, caller)
    base, name = Reader.selector(selector)
    classes = Arithmetic.classes(source, base:)
    names = classes.map { _1.constant_path.name.to_s }
    decls = Reader.declarations(signature)
    unless names.uniq == names && names.include?(base) && !names.include?(caller) &&
           names.sort == decls.map { _1.name.to_s.delete_prefix("::") }.sort
      raise ArgumentError, "expected distinct matching classes including the receiver"
    end
    candidates = classes.filter_map do |node|
      owner = node.constant_path.name.to_s
      klass = Reader.lookup(decls, CLASS, owner)
      parent = klass.super_class
      if node.superclass
        unless owner != base && parent && parent.args.empty? && parent.name.to_s.delete_prefix("::") == base
          raise ArgumentError, "expected matching direct inheritance from #{base}"
        end
      else
        raise ArgumentError, "unexpected RBS superclass" if parent
        next unless owner == base
      end
      method = Reader.only(node.body.body.select { _1.name.to_s == name }, "#{owner}##{name}")
      { selector: "#{owner}##{name}", span: NestedCall.span(method), computation: Piecewise.body(method, klass, name) }
    end
    raise ArgumentError, "base class must precede overrides" unless candidates.first.fetch(:selector) == selector
    candidates
  end

  def check(probe, probe_sig, source, signature)
    files = { caller: probe, caller_rbs: probe_sig, methods: source, methods_rbs: signature }
    raise ArgumentError, "expected UTF-8" unless files.values.all?(&:valid_encoding?)
    site = client(probe, probe_sig)
    methods = implementations(site.dig(:call, :selector), source, signature, site.fetch(:caller).split("#").first)
    req = { id: site.fetch(:caller), guard: site.fetch(:guard), methods: methods.map { _1.fetch(:computation) } }
    row = oracle([req], "--guarded-price").first
    report = { status: row.fetch("ok") ? "safe" : "unsafe", site:, methods:,
               sha256: files.transform_values { Digest::SHA256.hexdigest(_1) } }
    if (w = row["witness"])
      report[:witness] = { selector: methods.fetch(w.fetch("index")).fetch(:selector), amount: w.fetch("amount"), result: nil }
    end
    report
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/guarded_price.rb CALLER.rb CALLER.rbs METHODS.rb METHODS.rbs" unless ARGV.size == 4
  begin
    report = GuardedPrice.check(*ARGV.map { File.binread(_1).force_encoding("UTF-8") })
    puts JSON.generate(report)
    exit(report.fetch(:status) == "safe" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
