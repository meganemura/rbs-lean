# frozen_string_literal: true

require_relative "indexed_assignment"

# Recognize a fresh local that stays inside a pinned safe-navigation argument.
module SafeNavigation
  module_function

  TYPE_PARAM_SITE = {
    gem: "rbs", path: "lib/rbs/cli/validate.rb",
    class_name: "Validate", method: :validate_type_alias, receiver: "decl.decl.location",
    call: :aref, argument: ":type_params", scope: "guarded_type_params_argument",
    hoist: { index: 0, literal: ":type_params", type: :symbol_node, scope: "guarded_type_params_symbol" }
  }.freeze

  SITES = {
    "31f529f6dbcd2f2ce5012858adc21c4870a46910247c8e3d4a75d8275e981c46" => {
      gem: "rbs", version: "4.2.0", path: "lib/rbs/definition_builder.rb",
      class_name: "DefinitionBuilder", method: :define_method, receiver: "self_type_methods",
      call: :fetch, argument: "original.old_name", scope: "guarded_alias_argument",
      hoist: { index: 1, literal: "nil", type: :nil_node, local: :original_method, scope: "guarded_alias_nil_default" }
    },
    "b3e521814adafe9697f15a6f38c1e4f01ce5805cfe02420bdd8bc3a9928b8536" => {
      gem: "steep", version: "2.1.0", path: "lib/steep/server/master.rb",
      class_name: "GroupHandler", method: :process_response, receiver: "completion_handler",
      call: :call, argument: "handlers.values", scope: "guarded_completion_argument"
    },
    "9675a0e4bf501f616efd2cd61c718b257c6158898b7f57233449438a91c66750" => TYPE_PARAM_SITE.merge(version: "4.2.0"),
    "ea8268cd340484c4807e19b662c357a6396af8212f5594da6b99ff5a867d781e" =>
      TYPE_PARAM_SITE.merge(version: "4.3.0", snapshot_only: true),
    "de5759504f673d9c9f82c225691625a5d6525ef6f99265a716ef9e25cae99f6e" => {
      gem: "rbs", version: "4.2.0", path: "lib/rbs/collection/config/lockfile_generator.rb",
      class_name: "LockfileGenerator", method: :assign_gem, receiver: "entry",
      call: :fetch, argument: '"source"', scope: "guarded_lockfile_argument",
      hoist: { index: 0, literal: '"source"', type: :string_node, local: :src_data, scope: "guarded_lockfile_frozen_key" }
    }
  }.freeze

  def definition(source, site)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    owner = parsed.value.breadth_first_search do |node|
      node.is_a?(Prism::ClassNode) && node.constant_path.slice == site.fetch(:class_name)
    end
    methods = (owner&.body&.compact_child_nodes || []).filter_map do |node|
      next node if node.is_a?(Prism::DefNode)
      if node.is_a?(Prism::CallNode) && node.name == :private && !node.receiver && !node.block &&
         node.arguments&.arguments&.size == 1
        method = node.arguments.arguments.first
        method if method.is_a?(Prism::DefNode)
      end
    end
    Reader.only(methods.select { _1.name == site.fetch(:method) }, "guarded method")
  end

  def guarded_call(source, site)
    body = definition(source, site).body
    call = body.breadth_first_search do |node|
      node.is_a?(Prism::CallNode) && node.safe_navigation? && node.name == site.fetch(:call) &&
        !node.block && node.receiver&.slice == site.fetch(:receiver)
    end
    raise ArgumentError, "expected the guarded call with its argument" unless call&.arguments
    call
  end

  def argument(source, site)
    guarded_call(source, site).arguments.arguments.fetch(0)
  end

  def fresh?(name, source)
    name.match?(/\A[a-z_][a-zA-Z_0-9]*\z/) && !source.match?(/\b#{Regexp.escape(name.to_s)}\b/)
  end

  def pinned_site(before)
    site = SITES[Digest::SHA256.hexdigest(before)]
    raise ArgumentError, "expected a pinned RBS or Steep source file" unless site
    # The independent verifier uses RBS 4.2.0. For Tydy's 4.3.0 edit,
    # the fixed source digest binds the snapshot without loading the gem.
    return site if site[:snapshot_only]

    spec = Gem.loaded_specs.fetch(site.fetch(:gem))
    unless spec.version.to_s == site.fetch(:version) &&
           before.b == File.binread(File.join(spec.full_gem_path, site.fetch(:path)))
      raise ArgumentError, "expected the installed source to match the pinned version and bytes"
    end
    site
  end

  def validate_inside(before, after, site)
    old = argument(before, site)
    edited = argument(after, site)
    unless old.slice == site.fetch(:argument) &&
           IndexedAssignment.outside(before, old) == IndexedAssignment.outside(after, edited) &&
           edited.is_a?(Prism::ParenthesesNode) && edited.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected only the first guarded argument to change"
    end
    block = Reader.only(edited.body.body, "guarded argument")
    unless block.is_a?(Prism::BeginNode) && block.statements.is_a?(Prism::StatementsNode) &&
           !block.rescue_clause && !block.else_clause && !block.ensure_clause &&
           block.statements.body.size == 2
      raise ArgumentError, "expected a binding followed by a read inside the guard"
    end
    write, read = block.statements.body
    unless write.is_a?(Prism::LocalVariableWriteNode) && write.depth.zero? &&
           fresh?(write.name, before) &&
           write.value.slice == old.slice && IndexedAssignment.local?(read, write.name)
      raise ArgumentError, "expected one fresh local holding the original argument"
    end
  end

  def validate_hoist(before, after, site, read)
    hoist = site.fetch(:hoist)
    before_call = guarded_call(before, site)
    literal = before_call.arguments.arguments.fetch(hoist.fetch(:index))
    owner = definition(before, site).body
    statement = owner.breadth_first_search do |node|
      if hoist[:local]
        node.is_a?(Prism::LocalVariableWriteNode) && node.name == hoist.fetch(:local) && node.depth.zero?
      else
        node.is_a?(Prism::CallNode) && node.name == :validate_type_params && node.receiver&.slice == "@validator"
      end
    end
    unless literal.type == hoist.fetch(:type) && literal.slice == hoist.fetch(:literal) && statement &&
           IndexedAssignment.local?(read, read.name) && fresh?(read.name, before)
      raise ArgumentError, "expected extraction of the original literal into a fresh local"
    end
    if literal.is_a?(Prism::StringNode) && !literal.frozen?
      raise ArgumentError, "the string literal must be frozen"
    end
    prefix = before.byteslice(0, statement.location.start_offset)
    indent = prefix.lines.last
    unless indent.match?(/\A[ \t]*\z/) && statement.location.end_offset >= literal.location.end_offset
      raise ArgumentError, "expected the guarded statement on its own line"
    end
    assignment = "#{read.name} = #{literal.slice}\n#{indent}"
    unchanged = before.byteslice(statement.location.start_offset...literal.location.start_offset)
    tail = before.byteslice(literal.location.end_offset..)
    unless after == prefix + assignment + unchanged + read.name.to_s + tail
      raise ArgumentError, "expected only the literal extraction to change"
    end
  end

  def classify(before, after)
    site = pinned_site(before)
    if (hoist = site[:hoist])
      candidate = guarded_call(after, site).arguments.arguments[hoist.fetch(:index)]
      if candidate.is_a?(Prism::LocalVariableReadNode)
        validate_hoist(before, after, site, candidate)
        return [hoist.fetch(:type), hoist.fetch(:scope)]
      end
    end
    validate_inside(before, after, site)
    [:inside, site.fetch(:scope)]
  end

  def sharing_body(source, selector)
    owner, method = Reader.selector(selector)
    body = Arithmetic.definition(source, owner, method).body
    raise ArgumentError, "expected an ordinary method body" unless body.is_a?(Prism::StatementsNode)
    body
  end

  def sharing_call?(node)
    node.is_a?(Prism::CallNode) && node.safe_navigation? && !node.block &&
      node.receiver.is_a?(Prism::LocalVariableReadNode) && node.receiver.depth.zero? &&
      node.arguments&.arguments&.size == 2
  end

  def block_call(node)
    unless node.is_a?(Prism::CallNode) && node.block.is_a?(Prism::BlockNode) && !node.safe_navigation?
      raise ArgumentError, "expected an ordinary call with one block"
    end
    params = node.block.parameters
    unless params.is_a?(Prism::BlockParametersNode) && params.locals.empty? &&
           node.block.body.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected an explicit block parameter"
    end
    param = Reader.only(params.parameters&.compact_child_nodes, "block parameter")
    call = Reader.only(node.block.body.body, "guarded call in block")
    unless param.is_a?(Prism::RequiredParameterNode) && sharing_call?(call) &&
           IndexedAssignment.local?(call.receiver, param.name)
      raise ArgumentError, "expected the block parameter as the guarded receiver"
    end
    call
  end

  def block_driver(source, selector, call, allocation)
    if !allocation && call.name == :map && call.call_operator == "." && !call.arguments &&
       call.receiver.is_a?(Prism::LocalVariableReadNode) && call.receiver.depth.zero?
      return :block_sharing
    end
    unless call.arguments &&
           call.arguments.arguments.all? { _1.is_a?(Prism::LocalVariableReadNode) && _1.depth.zero? }
      raise ArgumentError, "expected a yield helper called with locals"
    end
    owner, caller = Reader.selector(selector)
    if allocation
      owner = allocated_owner(source, allocation, call)
    elsif call.receiver || call.call_operator
      raise ArgumentError, "expected map or a direct yield helper called with locals"
    end
    raise ArgumentError, "expected a separate yield helper" if call.name.to_s == caller
    helper = Arithmetic.definition(source, owner, call.name.to_s)
    params = helper.parameters&.compact_child_nodes || []
    unless params.size == call.arguments.arguments.size &&
           params.all? { _1.is_a?(Prism::RequiredParameterNode) } &&
           helper.body.is_a?(Prism::StatementsNode) && helper.body.body.any?
      raise ArgumentError, "expected only required positional parameters and a yield body"
    end
    params = params.map(&:name)
    unless helper.body.body.all? { |node|
      node.is_a?(Prism::YieldNode) && node.arguments&.arguments&.one? &&
        params.any? { IndexedAssignment.local?(node.arguments.arguments.first, _1) }
    }
      raise ArgumentError, "helper may only yield one of its parameters at each step"
    end
    allocation ? :allocated_yield_sharing : :yield_sharing
  end

  def allocated_owner(source, allocation, call)
    unless allocation.is_a?(Prism::LocalVariableWriteNode) && allocation.depth.zero? &&
           IndexedAssignment.local?(call.receiver, allocation.name) && call.call_operator == "."
      raise ArgumentError, "expected the fresh helper receiver to be saved once"
    end
    construct = allocation.value
    unless construct.is_a?(Prism::CallNode) && construct.name == :new && construct.call_operator == "." &&
           !construct.arguments && !construct.block && construct.receiver.is_a?(Prism::ConstantReadNode)
      raise ArgumentError, "expected a plain no-argument class construction"
    end
    class_name = construct.receiver.name.to_s
    klass = Reader.only(Arithmetic.classes(source).select { _1.constant_path.name.to_s == class_name }, "helper class")
    if klass.body.body.any? { _1.name == :initialize }
      raise ArgumentError, "expected no initializer in the helper class"
    end
    class_name
  end

  def enclosing_call(node, inner)
    offset = node.location.start_offset
    [node.slice.byteslice(0, inner.location.start_offset - offset),
     node.slice.byteslice(inner.location.end_offset - offset..)]
  end

  def classify_sharing(before, after, selector)
    old = sharing_body(before, selector)
    edited = sharing_body(after, selector)
    write, allocation, old_call = old.body.size == 2 ? [old.body.first, nil, old.body.last] : old.body
    unless [2, 3].include?(old.body.size) && write.is_a?(Prism::LocalVariableWriteNode) && write.depth.zero? &&
           write.value.is_a?(Prism::StringNode) && write.value.frozen?
      raise ArgumentError, "expected one frozen string shared by two guarded arguments"
    end
    if allocation
      unless edited.body.size == 2 && edited.body.first.slice == allocation.slice &&
             allocation.is_a?(Prism::LocalVariableWriteNode) && allocation.name != write.name
        raise ArgumentError, "expected the helper allocation to stay unchanged"
      end
    end
    new_call = allocation ? edited.body.last : Reader.only(edited.body, "inlined guarded call")
    direct = !allocation && sharing_call?(old_call)
    call, inlined = direct ? [old_call, new_call] : [block_call(old_call), block_call(new_call)]
    depth = direct ? 0 : 1
    unless call.receiver.name != write.name && call.arguments.arguments.all? { |arg|
      arg.is_a?(Prism::LocalVariableReadNode) && arg.name == write.name && arg.depth == depth
    }
      raise ArgumentError, "both arguments must read the original frozen local"
    end
    unless IndexedAssignment.outside(before, old) == IndexedAssignment.outside(after, edited) &&
           sharing_call?(inlined) && inlined.name == call.name && inlined.receiver.slice == call.receiver.slice &&
           inlined.arguments.arguments.all? { _1.is_a?(Prism::StringNode) && _1.frozen? && _1.slice == write.value.slice }
      raise ArgumentError, "expected the same receiver, call and interned literal in both arguments"
    end
    if direct
      [:sharing, "guarded_frozen_string_sharing"]
    else
      unless enclosing_call(old_call, call) == enclosing_call(new_call, inlined)
        raise ArgumentError, "expected an unchanged block invocation and parameter list"
      end
      kind = block_driver(before, selector, old_call, allocation)
      scope = { block_sharing: "guarded_frozen_string_block", yield_sharing: "guarded_frozen_string_yields",
                allocated_yield_sharing: "guarded_frozen_string_allocated_yields" }.fetch(kind)
      [kind, scope]
    end
  end

  def render(before, after, plan = classify(before, after))
    theorem = case plan.first
    when :nil_node
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (receiver : Run σ ε (Option ρ)) (argument : Run σ ε α)
            (invoke : ρ → α → Option δ → Run σ ε β) (state : σ) :
            followedBy (pureValue none) (withDefault receiver argument invoke) state =
              withDefault receiver argument invoke none state :=
          literal_default_preserves receiver argument invoke none (pureValue none) (fun _ => rfl) state
      LEAN
    when :symbol_node, :string_node
      value = plan.first == :symbol_node ? "type_params" : "source"
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (receiver : Run σ ε (Option ρ)) (argument : Run σ ε α)
            (invoke : ρ → α → String → Run σ ε β) (state : σ) :
            followedBy (pureValue "#{value}") (withDefault receiver argument invoke) state =
              withDefault receiver argument invoke "#{value}" state :=
          literal_default_preserves receiver argument invoke "#{value}"
            (pureValue "#{value}") (fun _ => rfl) state
      LEAN
    when :sharing
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (receiver : Run σ ε (Option ρ)) (value : α)
            (invoke : ρ → (α × α) → Run σ ε β) (state : σ) :
            sharedLiteral receiver (pureValue value) invoke state =
              repeatedLiteral receiver (pureValue value) invoke state :=
          literal_sharing_preserves receiver (pureValue value) invoke value (fun _ => rfl) state
      LEAN
    when :block_sharing
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (value : α) (invoke : ρ → (α × α) → Run σ ε β)
            (driver : (Option ρ → Run σ ε (Option β)) → Run σ ε γ) (state : σ) :
            followedBy (pureValue value) (fun shared =>
              driver fun receiver =>
                guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
              state =
            driver (fun receiver => repeatedLiteral (pureValue receiver) (pureValue value) invoke) state :=
          literal_block_preserves (pureValue value) invoke driver value (fun _ => rfl) state
      LEAN
    when :yield_sharing
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (value : α) (invoke : ρ → (α × α) → Run σ ε β)
            (targets : List (Option ρ)) (state : σ) :
            followedBy (pureValue value) (fun shared =>
              yieldSequence (fun receiver =>
                guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
                targets)
              state =
            yieldSequence (fun receiver => repeatedLiteral (pureValue receiver) (pureValue value) invoke) targets state :=
          literal_yields_preserve targets (pureValue value) invoke value (fun _ => rfl) state
      LEAN
    when :allocated_yield_sharing
      <<~LEAN
        open Rbs.IndexedOrAssign

        theorem preserves (value : α) (allocate : Run σ ε κ) (invoke : ρ → (α × α) → Run σ ε β)
            (driver : κ → (Option ρ → Run σ ε (Option β)) → Run σ ε γ) (state : σ) :
            followedBy (pureValue value) (fun shared =>
              followedBy allocate fun helper =>
                driver helper fun receiver =>
                  guarded { receiver := pureValue receiver, argument := pureValue (shared, shared), call := invoke })
              state =
            followedBy allocate (fun helper =>
              driver helper fun receiver => repeatedLiteral (pureValue receiver) (pureValue value) invoke) state :=
          literal_allocated_driver_preserves (pureValue value) allocate invoke driver value (fun _ => rfl) state
      LEAN
    else
      <<~LEAN
        theorem preserves (op : Send σ ε ρ α β) (state : σ) :
            bindArgument op id state = guarded op state :=
          binding_inside_preserves op id (fun _ => rfl) state
      LEAN
    end
    <<~LEAN
      import Rbs.SafeNavigation

      -- Before SHA-256 #{Digest::SHA256.hexdigest(before)}
      -- After SHA-256 #{Digest::SHA256.hexdigest(after)}
      open Rbs.SafeNavigation

      #{theorem.chomp}
    LEAN
  end

  def cli(argv)
    mode, *paths = argv
    sharing = %w[issue-sharing verify-sharing].include?(mode)
    selector = paths.shift if sharing
    mode = mode.delete_suffix("-sharing") if sharing
    verify = mode == "verify"
    unless (verify && paths.size == 3) || (mode == "issue" && paths.size == 2)
      raise ArgumentError, "usage: issue|verify BEFORE.rb AFTER.rb [PROOF.lean] or issue-sharing|verify-sharing Owner#method BEFORE.rb AFTER.rb [PROOF.lean]"
    end
    before, after = paths.first(2).map { File.read(_1, encoding: "UTF-8") }
    kind, scope = plan = sharing ? classify_sharing(before, after, selector) : classify(before, after)
    proof = render(before, after, plan)
    if verify && File.binread(paths.last) != proof.b
      warn JSON.generate(status: "mismatch", reason: "proof differs from regeneration")
      return 1
    end
    ArithmeticCertificate.replay(proof)
    if verify
      check = { nil_node: "hoisted_argument_is_nil_literal", symbol_node: "hoisted_argument_is_symbol_literal",
                string_node: "hoisted_argument_is_frozen_string_literal" }
        .fetch(kind, "argument_remains_under_nil_guard")
      if sharing
        report = IndexedAssignment.report(nil, proof, scope:)
        report[:checks] = %w[unchanged_guarded_call same_frozen_literal regenerated_lean_proof]
        report.fetch(:assumptions)[0] = "The program cannot observe or modify the eliminated local."
        if kind == :block_sharing
          report.fetch(:checks) << "unchanged_map_and_verified_original_capture"
          report.fetch(:assumptions) << "The caller of the block observes its state transition without introspecting its closure."
        elsif kind == :yield_sharing
          report.fetch(:checks) << "helper_only_yields_unmodified_positional_parameters"
          report.fetch(:assumptions) << "The helper call dispatches to the checked implementation at runtime."
        elsif kind == :allocated_yield_sharing
          report.fetch(:checks).concat(%w[unchanged_helper_allocation no_initializer_in_declared_helper_class helper_only_yields_unmodified_positional_parameters])
          report.fetch(:assumptions) << "At runtime the constant and allocation select the declared helper class, and the call selects its checked implementation."
        end
      else
        report = IndexedAssignment.report(nil, proof, scope:, extra_checks: ["pinned_original_source", check])
      end
      if %i[string_node sharing block_sharing yield_sharing allocated_yield_sharing].include?(kind)
        report.fetch(:assumptions) << "CRuby preserves the identity of this plain frozen string literal."
      end
      puts JSON.generate(report)
    else
      $stdout.write(proof)
    end
    0
  rescue ArgumentError, KeyError, SystemCallError => error
    warn JSON.generate(status: "unsupported", reason: error.message)
    2
  end
end

exit SafeNavigation.cli(ARGV) if $PROGRAM_NAME == __FILE__
