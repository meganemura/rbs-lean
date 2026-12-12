# frozen_string_literal: true

# Extract a guarded Integer use and every supplied direct implementation.
# Runtime dispatch coverage outside these inputs remains an assumption.
require_relative "piecewise"
require_relative "nested_call"

module GuardedPrice
  module_function

  INTEGER = { required: true, nullable: false, type: ["Integer"] }.freeze
  CLASS = RBS::AST::Declarations::Class

  # Reject uninitialized reads (including x = x) and any local used
  # both as an Integer and a receiver. The two subsequences then have
  # disjoint names and retain the order of all writes to each local.
  def partition_copies(copies, integers, receivers, arg, receiver)
    kinds = integers.to_h { [_1, :integer] }.merge(receivers.to_h { [_1, :receiver] })
    result = copies.partition do |dst, src|
      kind = kinds[src] or raise ArgumentError, "unbound local"
      raise ArgumentError, "mixed Integer and receiver copies" if kinds[dst] && kinds[dst] != kind
      kinds[dst] = kind
      kind == :integer
    end
    unless kinds[arg] == :integer && kinds[receiver] == :receiver
      raise ArgumentError, "expected an Integer argument and a receiver"
    end
    result
  end

  def client(source, signature)
    owner, name, params, body = NestedCall.client(source)
    decls = Reader.declarations(signature)
    klass = Reader.lookup(decls, CLASS, owner)
    f = Reader.method_type(klass, name)
    types = f.required_positionals
    unless decls.one? && !klass.super_class && params.size == types.size &&
           Reader.domain(f.return_type) == INTEGER && body.size >= 2
      raise ArgumentError, "expected one caller with matching parameters, guard and Integer result"
    end
    early, *between, use = body
    unless use.is_a?(Prism::CallNode) && use.call_operator == "." && use.name == :bit_length &&
           !use.arguments && !use.block
      raise ArgumentError, "expected Integer#bit_length"
    end
    call = use.receiver
    arg = NestedCall.unary(call)
    raise ArgumentError, "expected a local argument" unless arg.is_a?(Prism::LocalVariableReadNode) && arg.depth.zero?
    integers, receivers = params.partition do |param|
      type = types[params.index(param)].type
      next false if type.is_a?(RBS::Types::ClassInstance) && type.name.to_s != "::Integer" && type.name.absolute?
      raise ArgumentError, "expected Integer or absolute receiver" unless Reader.domain(type) == INTEGER
      true
    end
    unless early.is_a?(Prism::IfNode) && early.predicate.is_a?(Prism::CallNode) &&
           early.predicate.receiver.is_a?(Prism::LocalVariableReadNode) &&
           integers.include?(checked = early.predicate.receiver.name)
      raise ArgumentError, "expected a guard on an Integer parameter"
    end
    guard = Piecewise.guard(early, checked)
    raise ArgumentError, "expected early return 0" unless guard.fetch(:result) == 0
    copies, moves = partition_copies(Origins.copies(between), integers, receivers, arg.name, call.receiver.name)
    flow = { parameters: integers, checked:, copies:, reads: [arg.name] }
    dispatch = { parameters: receivers, copies: moves, reads: [call.receiver.name] }
    calls = receivers.map { NestedCall.call(call, params.index(_1), types) }
    site = { caller: "#{owner}##{name}", guard: guard.fetch(:test), guard_span: NestedCall.span(early) }
    [site, flow, dispatch, calls, params, types, arg]
  end

  def implementations(selectors, source, signature, caller)
    bases = selectors.map { Reader.selector(_1).first }.uniq
    name = Reader.selector(selectors.first).last
    classes = Arithmetic.classes(source, bases:)
    names = classes.map { _1.constant_path.name.to_s }
    decls = Reader.declarations(signature)
    unless names.uniq == names && (bases - names).empty? && !names.include?(caller) &&
           names.sort == decls.map { _1.name.to_s.delete_prefix("::") }.sort
      raise ArgumentError, "expected distinct matching classes including receiver roots"
    end
    groups = bases.to_h { [_1, []] }
    classes.each do |node|
      owner = node.constant_path.name.to_s
      klass = Reader.lookup(decls, CLASS, owner)
      parent = klass.super_class
      if node.superclass
        base = node.superclass.name.to_s
        unless !bases.include?(owner) && parent && parent.args.empty? && parent.name.to_s.delete_prefix("::") == base
          raise ArgumentError, "expected matching direct inheritance from #{base}"
        end
        raise ArgumentError, "base class must precede overrides" if groups.fetch(base).empty?
      else
        raise ArgumentError, "unexpected RBS superclass" if parent
        next unless bases.include?(owner)
        base = owner
      end
      method = Reader.only(node.body.body.select { _1.name.to_s == name }, "#{owner}##{name}")
      groups.fetch(base) << { selector: "#{owner}##{name}", span: NestedCall.span(method),
                              computation: Piecewise.body(method, klass, name) }
    end
    selectors.map { groups.fetch(Reader.selector(_1).first) }
  end

  def check(probe, probe_sig, source, signature)
    files = { caller: probe, caller_rbs: probe_sig, methods: source, methods_rbs: signature }
    raise ArgumentError, "expected UTF-8" unless files.values.all?(&:valid_encoding?)
    site, flow, dispatch, calls, params, types, arg = client(probe, probe_sig)
    selectors = calls.map { _1.fetch(:selector) }
    groups = implementations(selectors, source, signature, site.fetch(:caller).split("#").first)
    bodies = groups.map { |group| group.map { _1.fetch(:computation) } }
    req = { id: site.fetch(:caller), guard: site.fetch(:guard) }
    if groups.size > 1 || !dispatch[:copies].empty?
      req[:dispatch] = dispatch.merge(groups: bodies)
      site[:dispatch] = dispatch.merge(selectors:)
    else
      req[:methods] = bodies.first
    end
    if req[:dispatch] || flow[:parameters].size > 1 || !flow[:copies].empty?
      site[:flow] = req[:flow] = flow
    end
    row = oracle([req], "--guarded-price").first
    index = req[:dispatch] ? row.fetch("receiver_origin") : 0
    site[:call] = calls.fetch(index)
    methods = groups.fetch(index)
    origin = flow[:parameters].fetch(req[:flow] ? row.fetch("origin") : 0)
    position = params.index(origin)
    site[:amount] = { name: arg.name, position:, span: NestedCall.span(arg), type_span: NestedCall.type_span(types[position].type) }
    report = { status: row.fetch("ok") ? "safe" : "unsafe", site:, methods:,
               sha256: files.transform_values { Digest::SHA256.hexdigest(_1) } }
    if (w = row["witness"])
      report[:witness] = { selector: methods.fetch(w.fetch("index")).fetch(:selector), amount: w.fetch("amount"), result: nil }
      if req[:flow]
        report[:witness][:inputs] = flow[:parameters].zip(w.fetch("inputs")).to_h
      end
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
