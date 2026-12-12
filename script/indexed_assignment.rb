# frozen_string_literal: true

require_relative "arithmetic_certificate"

module IndexedAssignment
  module_function

  ANCESTOR_SITE = "RBS::AncestorGraph#register"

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

  def graph_receiver(source)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid ancestor graph Ruby" unless parsed.success?
    method = parsed.value.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :register }
    unless method&.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected the ancestor graph registration method"
    end
    call = method.body.body.first
    unless call.is_a?(Prism::CallNode) && call.name == :<< && !call.call_operator && !call.block &&
           local?(Reader.only(call.arguments&.arguments, "parent node"), :parent) &&
           call.receiver.is_a?(Prism::ParenthesesNode) && call.receiver.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected the parent append on the indexed assignment result"
    end
    Reader.only(call.receiver.body.body, "parent append receiver")
  end

  def validate_graph(before, after)
    spec = Gem.loaded_specs.fetch("rbs")
    original = File.join(spec.full_gem_path, "lib/rbs/ancestor_graph.rb")
    unless spec.version.to_s == "4.2.0" && before.b == File.binread(original)
      raise ArgumentError, "expected the installed RBS 4.2.0 ancestor graph"
    end
    original = graph_receiver(before)
    edited = graph_receiver(after)
    unless original.is_a?(Prism::IndexOrWriteNode) && original.slice == "parents[child] ||= Set[]" &&
           edited.is_a?(Prism::BeginNode) && edited.statements.is_a?(Prism::StatementsNode) &&
           !edited.rescue_clause && !edited.else_clause && !edited.ensure_clause &&
           outside(before, original) == outside(after, edited)
      raise ArgumentError, "expected a begin expression replacing just the parent cache assignment"
    end
    index = Reader.only(original.arguments&.arguments, "child key")
    expansion(before, edited.statements.body, original.receiver, index, original.value)
  end

  def render(before, after, selector)
    graph = selector == ANCESTOR_SITE
    graph ? validate_graph(before, after) : validate(before, after, selector)
    theorem = if graph
      <<~LEAN
        theorem preserves (op : Operations σ ε ρ α ι) (append : α → Run σ ε β) (state : σ) :
            followedBy (cached op) append state = followedBy (original op) append state :=
          continued_preserves op append state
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
      scope = selector == ANCESTOR_SITE ? "ancestor_graph_append" : "indexed_assignment"
      puts JSON.generate(status: "verified", scope:, sha256: Digest::SHA256.hexdigest(proof))
    else
      $stdout.write(proof)
    end
    0
  rescue ArgumentError, SystemCallError => error
    warn JSON.generate(status: "unsupported", reason: error.message)
    2
  end
end

exit IndexedAssignment.cli(ARGV) if $PROGRAM_NAME == __FILE__
