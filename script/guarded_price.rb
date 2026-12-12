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
    receiver = call.receiver.name
    unless arg.is_a?(Prism::LocalVariableReadNode) && arg.depth.zero? && params.include?(receiver)
      raise ArgumentError, "expected a local argument and a parameter as receiver"
    end
    integers = params - [receiver]
    unless integers.all? { |p| Reader.domain(types[params.index(p)].type) == INTEGER }
      raise ArgumentError, "expected Integer parameters apart from receiver"
    end
    unless early.is_a?(Prism::IfNode) && early.predicate.is_a?(Prism::CallNode) &&
           early.predicate.receiver.is_a?(Prism::LocalVariableReadNode) &&
           integers.include?(checked = early.predicate.receiver.name)
      raise ArgumentError, "expected a guard on an Integer parameter"
    end
    guard = Piecewise.guard(early, checked)
    raise ArgumentError, "expected early return 0" unless guard.fetch(:result) == 0
    copies = Origins.copies(between)
    if copies.flatten.include?(receiver) || arg.name == receiver
      raise ArgumentError, "receiver cannot participate in integer copies"
    end
    # Prism also parses an uninitialized self-copy (x = x) as a local read.
    bound = integers.dup
    copies.each do |dst, src|
      raise ArgumentError, "expected a previously bound local" unless bound.include?(src)
      bound << dst
    end
    raise ArgumentError, "unbound argument" unless bound.include?(arg.name)
    flow = { parameters: integers, checked:, copies:, reads: [arg.name] }
    site = { caller: "#{owner}##{name}", guard: guard.fetch(:test), guard_span: NestedCall.span(early),
             call: NestedCall.call(call, params.index(receiver), types) }
    [site, flow, params, types, arg]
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
    site, flow, params, types, arg = client(probe, probe_sig)
    methods = implementations(site.dig(:call, :selector), source, signature, site.fetch(:caller).split("#").first)
    req = { id: site.fetch(:caller), guard: site.fetch(:guard), methods: methods.map { _1.fetch(:computation) } }
    # The direct two-parameter case retains its original report shape.
    if flow[:parameters].size > 1 || !flow[:copies].empty?
      site[:flow] = req[:flow] = flow
    end
    row = oracle([req], "--guarded-price").first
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
