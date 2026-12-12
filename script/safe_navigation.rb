# frozen_string_literal: true

require_relative "indexed_assignment"

# Recognize a fresh local that stays inside the first argument of the
# guarded alias lookup in the installed RBS definition builder.
module SafeNavigation
  module_function

  ORIGINAL_SHA256 = "31f529f6dbcd2f2ce5012858adc21c4870a46910247c8e3d4a75d8275e981c46"

  def argument(source)
    body = IndexedAssignment.pinned_body(source, :define_method)
    call = body.breadth_first_search do |node|
      node.is_a?(Prism::CallNode) && node.safe_navigation? && node.name == :fetch && !node.block &&
        IndexedAssignment.local?(node.receiver, :self_type_methods)
    end
    args = call&.arguments&.arguments
    unless args&.size == 2 && args.last.is_a?(Prism::NilNode)
      raise ArgumentError, "expected the guarded self-type lookup and its nil fallback"
    end
    args.first
  end

  def validate(before, after)
    spec = Gem.loaded_specs.fetch("rbs")
    path = File.join(spec.full_gem_path, "lib/rbs/definition_builder.rb")
    unless spec.version.to_s == "4.2.0" && Digest::SHA256.hexdigest(before) == ORIGINAL_SHA256 &&
           before.b == File.binread(path)
      raise ArgumentError, "expected the pinned RBS 4.2.0 definition builder"
    end
    old = argument(before)
    edited = argument(after)
    unless old.slice == "original.old_name" &&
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
           write.name.match?(/\A[a-z_][a-zA-Z_0-9]*\z/) &&
           !before.match?(/\b#{Regexp.escape(write.name.to_s)}\b/) &&
           write.value.slice == old.slice && IndexedAssignment.local?(read, write.name)
      raise ArgumentError, "expected one fresh local holding the original argument"
    end
  end

  def render(before, after)
    validate(before, after)
    <<~LEAN
      import Rbs.SafeNavigation

      -- Before SHA-256 #{Digest::SHA256.hexdigest(before)}
      -- After SHA-256 #{Digest::SHA256.hexdigest(after)}
      open Rbs.SafeNavigation

      theorem preserves (op : Send σ ε ρ α β) (state : σ) :
          bindArgument op id state = guarded op state :=
        binding_inside_preserves op id (fun _ => rfl) state
    LEAN
  end

  def cli(argv)
    mode, *paths = argv
    verify = mode == "verify"
    unless (verify && paths.size == 3) || (mode == "issue" && paths.size == 2)
      raise ArgumentError, "usage: issue|verify BEFORE.rb AFTER.rb [PROOF.lean]"
    end
    proof = render(*paths.first(2).map { File.read(_1, encoding: "UTF-8") })
    if verify && File.binread(paths.last) != proof.b
      warn JSON.generate(status: "mismatch", reason: "proof differs from regeneration")
      return 1
    end
    ArithmeticCertificate.replay(proof)
    if verify
      report = IndexedAssignment.report(nil, proof, scope: "guarded_alias_argument",
                                       extra_checks: %w[pinned_original_source argument_remains_under_nil_guard])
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
