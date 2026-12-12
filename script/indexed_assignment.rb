# frozen_string_literal: true

require_relative "arithmetic_certificate"

module IndexedAssignment
  module_function

  ANCESTOR_SITE = "RBS::AncestorGraph#register"
  FACTORY_SITE = "Steep::AST::Types::Factory#method_type"
  RESOLVER_SITE = "RBS::Resolver::TypeNameResolver#try_cache"
  PINNED = {
    ANCESTOR_SITE => ["rbs", "4.2.0", "lib/rbs/ancestor_graph.rb",
                      "9ee16a3d021b8a26040405d529b0f058c26fac4eeac6111d531ebfcb2c263459"],
    FACTORY_SITE => ["steep", "2.1.0", "lib/steep/ast/types/factory.rb",
                     "b2ecb4aa3538e443005fafa310d740b7f68d9f6a16f5feff2469fb4909d29a5d"],
    RESOLVER_SITE => ["rbs", "4.2.0", "lib/rbs/resolver/type_name_resolver.rb",
                      "c272467aa2694f00cd92bf4136e1be69c7c7368767a77bd848b6708cdf58ace9"]
  }.freeze

  def statements(source, selector)
    owner, name = Reader.selector(selector)
    method = Arithmetic.definition(source, owner, name)
    unless method.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected an ordinary method body"
    end
    method.body
  end

  def operand?(node)
    return false unless node.is_a?(Prism::CallNode) && node.name == :call &&
                        node.call_operator == "." && !node.arguments && !node.block
    node.receiver.is_a?(Prism::LocalVariableReadNode) && node.receiver.depth.zero?
  end

  def local?(node, name)
    node.is_a?(Prism::LocalVariableReadNode) && node.depth.zero? && node.name == name
  end

  def address?(node, method, recv, slot, arity)
    node.is_a?(Prism::CallNode) && node.name == method && !node.call_operator && !node.block &&
      local?(node.receiver, recv) && node.arguments&.arguments&.size == arity &&
      local?(node.arguments.arguments.first, slot)
  end

  def outside(source, body)
    [source.byteslice(0, body.location.start_offset),
     source.byteslice(body.location.end_offset..)]
  end

  def validate(before, after, selector)
    raise ArgumentError, "expected UTF-8 Ruby sources" unless before.valid_encoding? && after.valid_encoding?
    old = statements(before, selector)
    edited = statements(after, selector)
    raise ArgumentError, "bytes outside the edited method body changed" unless outside(before, old) == outside(after, edited)

    assign = Reader.only(old.body, "indexed assignment")
    unless assign.is_a?(Prism::IndexOrWriteNode) && !assign.call_operator && !assign.block
      raise ArgumentError, "expected one ordinary indexed ||= assignment"
    end
    receiver = assign.receiver
    index = Reader.only(assign.arguments&.arguments, "index")
    rhs = assign.value
    unless [receiver, index, rhs].all? { operand?(_1) }
      raise ArgumentError, "expected direct calls on local operands"
    end

    expansion(before, edited.body, receiver, index, rhs)
  end

  def expansion(before, nodes, receiver, index, rhs)
    save_receiver, save_index, expression = nodes
    writes = [save_receiver, save_index]
    unless nodes.size == 3 && writes.all? { _1.is_a?(Prism::LocalVariableWriteNode) && _1.depth.zero? }
      raise ArgumentError, "expected two temporary assignments followed by the short circuit"
    end
    recv, slot = writes.map(&:name)
    fresh = [recv, slot].all? do |name|
      name.match?(/\A[a-z_][a-zA-Z_0-9]*\z/) && !before.match?(/\b#{Regexp.escape(name.to_s)}\b/)
    end
    unless recv != slot && fresh
      raise ArgumentError, "temporary names must be different and unused in the original"
    end
    unless writes.map { _1.value.slice } == [receiver.slice, index.slice]
      raise ArgumentError, "temporary assignments changed the address or its order"
    end
    unless expression.is_a?(Prism::OrNode) && expression.operator == "||" &&
           address?(expression.left, :[], recv, slot, 1) && !expression.left.attribute_write? &&
           expression.right.is_a?(Prism::ParenthesesNode) &&
           expression.right.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a short circuit using the saved address"
    end
    write = Reader.only(expression.right.body.body, "indexed write")
    unless address?(write, :[]=, recv, slot, 2) && write.attribute_write? &&
           write.arguments.arguments.last.slice == rhs.slice
      raise ArgumentError, "expected an indexed assignment using both saved locals and the original right-hand side"
    end
  end

  def pinned_body(source, name)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    method = parsed.value.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == name }
    unless method&.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected #{name} with an ordinary body"
    end
    method.body
  end

  def graph_receiver(source)
    call = pinned_body(source, :register).body.first
    unless call.is_a?(Prism::CallNode) && call.name == :<< && !call.call_operator && !call.block &&
           local?(Reader.only(call.arguments&.arguments, "parent node"), :parent) &&
           call.receiver.is_a?(Prism::ParenthesesNode) && call.receiver.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected the parent append on the indexed assignment result"
    end
    Reader.only(call.receiver.body.body, "parent append receiver")
  end

  def require_installed_source(before, selector)
    gem_name, version, path, digest = PINNED.fetch(selector)
    spec = Gem.loaded_specs.fetch(gem_name)
    unless spec.version.to_s == version && Digest::SHA256.hexdigest(before) == digest &&
           before.b == File.binread(File.join(spec.full_gem_path, path))
      raise ArgumentError, "expected #{path} from the installed #{gem_name} #{version}"
    end
  end

  def validate_graph(before, after)
    require_installed_source(before, ANCESTOR_SITE)
    original = graph_receiver(before)
    edited = graph_receiver(after)
    validate_begin(before, after, original, edited, "parents[child] ||= Set[]")
  end

  def validate_factory(before, after)
    require_installed_source(before, FACTORY_SITE)
    original = pinned_body(before, :method_type)
    edited = pinned_body(after, :method_type)
    assign = Reader.only(original.body, "method type cache assignment")
    unless assign.is_a?(Prism::IndexOrWriteNode) && !assign.call_operator && !assign.block &&
           assign.receiver.is_a?(Prism::InstanceVariableReadNode) && assign.receiver.name == :@method_type_cache &&
           outside(before, original) == outside(after, edited)
      raise ArgumentError, "expected only the method type cache assignment to change"
    end
    key = Reader.only(assign.arguments&.arguments, "method type key")
    raise ArgumentError, "expected the method type parameter" unless local?(key, :method_type)
    expansion(before, edited.body, assign.receiver, key, assign.value)
  end

  def validate_begin(before, after, original, edited, expected)
    unless original.is_a?(Prism::IndexOrWriteNode) && original.slice == expected &&
           edited.is_a?(Prism::BeginNode) && edited.statements.is_a?(Prism::StatementsNode) &&
           !edited.rescue_clause && !edited.else_clause && !edited.ensure_clause &&
           outside(before, original) == outside(after, edited)
      raise ArgumentError, "expected a begin expression replacing just the cache assignment"
    end
    key = Reader.only(original.arguments&.arguments, "cache key")
    expansion(before, edited.statements.body, original.receiver, key, original.value)
  end

  def validate_resolver(before, after)
    require_installed_source(before, RESOLVER_SITE)
    original, edited = [before, after].map { pinned_body(_1, :try_cache).body.first }
    unless [original, edited].all? { _1.is_a?(Prism::LocalVariableWriteNode) && _1.name == :inner && _1.depth.zero? }
      raise ArgumentError, "expected the cache result to be assigned to inner"
    end
    validate_begin(before, after, original.value, edited.value, "cache[context] ||= {}")
  end

  def render(before, after, selector)
    case selector
    when ANCESTOR_SITE then validate_graph(before, after)
    when FACTORY_SITE then validate_factory(before, after)
    when RESOLVER_SITE then validate_resolver(before, after)
    else validate(before, after, selector)
    end
    theorem = if [ANCESTOR_SITE, RESOLVER_SITE].include?(selector)
      continuation = selector == ANCESTOR_SITE ? "append" : "lookup"
      <<~LEAN
        theorem preserves (op : Operations σ ε ρ α ι) (#{continuation} : α → Run σ ε β) (state : σ) :
            followedBy (cached op) #{continuation} state = followedBy (original op) #{continuation} state :=
          continued_preserves op #{continuation} state
      LEAN
    else
      <<~LEAN
        theorem preserves (op : Operations σ ε ρ α ι) (state : σ) :
            cached op state = original op state :=
          cached_preserves op state
      LEAN
    end
    <<~LEAN
      import Rbs.IndexedOrAssign

      -- Verification regenerates this file from the Ruby snapshots.
      -- Before SHA-256 #{Digest::SHA256.hexdigest(before)}
      -- After SHA-256 #{Digest::SHA256.hexdigest(after)}
      open Rbs.IndexedOrAssign

      #{theorem.chomp}
    LEAN
  end

  def cli(argv)
    mode, selector, *paths = argv
    verify = mode == "verify"
    unless (verify && paths.size == 3) || (mode == "issue" && paths.size == 2)
      raise ArgumentError, "usage: issue|verify Owner#method BEFORE.rb AFTER.rb [PROOF.lean]"
    end
    before, after = paths.first(2).map { File.read(_1, encoding: "UTF-8") }
    proof = render(before, after, selector)
    if verify && File.binread(paths.last) != proof.b
      warn JSON.generate(status: "mismatch", reason: "proof differs from regeneration")
      return 1
    end
    ArithmeticCertificate.replay(proof)
    if verify
      puts JSON.generate(report(selector, proof))
    else
      $stdout.write(proof)
    end
    0
  rescue ArgumentError, KeyError, SystemCallError => error
    warn JSON.generate(status: "unsupported", reason: error.message)
    2
  end

  def report(selector, proof, scope: nil, extra_checks: [])
    scope ||= { ANCESTOR_SITE => "ancestor_graph_append", FACTORY_SITE => "method_type_cache",
                RESOLVER_SITE => "type_name_cache" }.fetch(selector, "indexed_assignment")
    checks = ["unchanged_operands_and_context", "fresh_locals", "regenerated_lean_proof"] + extra_checks
    checks << "pinned_original_source" if PINNED.key?(selector)
    {
      status: "verified", scope:, checks:, sha256: Digest::SHA256.hexdigest(proof),
      assumptions: [
        "The program cannot observe or modify the introduced locals.",
        "The program cannot distinguish the two source and location layouts.",
        "An operation that runs terminates normally or raises a modeled exception."
      ]
    }
  end
end

exit IndexedAssignment.cli(ARGV) if $PROGRAM_NAME == __FILE__
