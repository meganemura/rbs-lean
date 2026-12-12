# frozen_string_literal: true

require_relative "indexed_assignment"

# Recognize a fresh local that stays inside a pinned safe-navigation argument.
module SafeNavigation
  module_function

  SITES = {
    "31f529f6dbcd2f2ce5012858adc21c4870a46910247c8e3d4a75d8275e981c46" => {
      gem: "rbs", version: "4.2.0", path: "lib/rbs/definition_builder.rb",
      class_name: "DefinitionBuilder", method: :define_method, receiver: "self_type_methods",
      call: :fetch, argument: "original.old_name", scope: "guarded_alias_argument"
    },
    "b3e521814adafe9697f15a6f38c1e4f01ce5805cfe02420bdd8bc3a9928b8536" => {
      gem: "steep", version: "2.1.0", path: "lib/steep/server/master.rb",
      class_name: "GroupHandler", method: :process_response, receiver: "completion_handler",
      call: :call, argument: "handlers.values", scope: "guarded_completion_argument"
    }
  }.freeze

  def definition(source, site)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    owner = parsed.value.breadth_first_search do |node|
      node.is_a?(Prism::ClassNode) && node.constant_path.slice == site.fetch(:class_name)
    end
    methods = owner&.body&.compact_child_nodes || []
    Reader.only(methods.select { _1.is_a?(Prism::DefNode) && _1.name == site.fetch(:method) }, "guarded method")
  end

  def argument(source, site)
    body = definition(source, site).body
    call = body.breadth_first_search do |node|
      node.is_a?(Prism::CallNode) && node.safe_navigation? && node.name == site.fetch(:call) &&
        !node.block && node.receiver&.slice == site.fetch(:receiver)
    end
    call&.arguments&.arguments&.first || raise(ArgumentError, "expected the guarded call with its argument")
  end

  def pinned_site(before)
    site = SITES[Digest::SHA256.hexdigest(before)]
    raise ArgumentError, "expected a pinned RBS or Steep source file" unless site
    spec = Gem.loaded_specs.fetch(site.fetch(:gem))
    unless spec.version.to_s == site.fetch(:version) &&
           before.b == File.binread(File.join(spec.full_gem_path, site.fetch(:path)))
      raise ArgumentError, "expected the installed source to match the pinned version and bytes"
    end
    site
  end

  def validate(before, after)
    site = pinned_site(before)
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
           write.name.match?(/\A[a-z_][a-zA-Z_0-9]*\z/) &&
           !before.match?(/\b#{Regexp.escape(write.name.to_s)}\b/) &&
           write.value.slice == old.slice && IndexedAssignment.local?(read, write.name)
      raise ArgumentError, "expected one fresh local holding the original argument"
    end
    site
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
    before, after = paths.first(2).map { File.read(_1, encoding: "UTF-8") }
    proof = render(before, after)
    if verify && File.binread(paths.last) != proof.b
      warn JSON.generate(status: "mismatch", reason: "proof differs from regeneration")
      return 1
    end
    ArithmeticCertificate.replay(proof)
    if verify
      report = IndexedAssignment.report(nil, proof, scope: pinned_site(before).fetch(:scope),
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
