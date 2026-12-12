# frozen_string_literal: true

# Replay only regenerated Lean. Supplied certificate bytes and application
# files are data and are never interpreted as commands.
require_relative "arithmetic"

module ArithmeticCertificate
  module_function

  def number(n)
    raise ArgumentError, "expected integer" unless n.is_a?(Integer)
    n.negative? ? "(#{n})" : n.to_s
  end

  def term(node, local: false)
    if local
      return ".read" if node == "local"
      return "(.plain #{term(node)})" unless node.is_a?(Array)
    end
    case node
    when "amount" then ".amount"
    when Integer then "(.literal #{number(node)})"
    when Hash
      raise ArgumentError, "expected fallback" unless node.keys == [:or]
      "(.keywordOr #{number(node.fetch(:or))})"
    when Array
      raise ArgumentError, "expected addition" unless node.first == "+" && node.size == 3
      "(.add #{term(node[1], local:)} #{term(node[2], local:)})"
    else
      raise ArgumentError, "unknown arithmetic term"
    end
  end

  def declaration(side, parsed)
    info = parsed.fetch(:sha256)
    code = parsed.fetch(:computation)
    default = code.fetch(:default)
    fallback = default.nil? ? "none" : "some #{number(default)}"
    body = term(code.fetch(:body), local: code.key?(:let))
    lines = ["-- #{side} Ruby SHA-256 #{info.fetch(:ruby)}", "-- #{side} RBS SHA-256 #{info.fetch(:rbs)}"]
    if code.key?(:let)
      lines << "def #{side}Local : LocalMethod := ⟨#{fallback}, #{term(code.fetch(:let))}, #{body}⟩"
      lines << "def #{side} : Method := inlineLocal #{side}Local"
      lines << "def #{side}Result := runLocal #{side}Local"
      lines << "theorem #{side}Correct (i : Input) : run #{side} i = #{side}Result i := inlineLocal_correct _ _"
    else
      lines << "def #{side} : Method := ⟨#{fallback}, #{body}⟩"
      lines << "def #{side}Result := run #{side}"
      lines << "theorem #{side}Correct (i : Input) : run #{side} i = #{side}Result i := rfl"
    end
    lines.join("\n")
  end

  def render(selector, a, b)
    Reader.selector(selector)
    key = a.fetch(:name)
    raise ArgumentError, "expected a common keyword" unless key == b.fetch(:name) && /\A[a-z_]\w*\z/.match?(key)
    library = [a, b].any? { _1.fetch(:computation).key?(:let) } ? "ArithmeticLocal" : "Arithmetic"
    <<~LEAN
      import Rbs.#{library}

      -- Integer result equality for #{selector}. File binding is checked by the replay tool.
      namespace PriceCertificate
      open Rbs.Arithmetic

      #{declaration("original", a)}

      #{declaration("edited", b)}

      theorem checked : witness original edited = none := by decide +kernel

      theorem preserves (c : Rbs.Binding.Call) (h : Rbs.CallShape.Calls (contract "#{key}") c) :
          ∃ i, c = call "#{key}" i ∧ originalResult i = editedResult i := by
        obtain ⟨i, origin, same⟩ := (agreement_iff "#{key}" original edited).mp checked c h
        exact ⟨i, origin, (originalCorrect i).symm.trans (same.trans (editedCorrect i))⟩

      end PriceCertificate
    LEAN
  end

  def replay(text)
    Dir.mktmpdir("arithmetic-proof") do |dir|
      path = File.join(dir, "PriceCertificate.lean")
      File.binwrite(path, text)
      output, status = Open3.capture2e("lake", "env", "lean", "-DwarningAsError=true", path,
                                      chdir: File.expand_path("..", __dir__))
      raise ArgumentError, "Lean rejected the generated proof: #{output}" unless status.success?
    end
  end

  def cli(argv)
    mode, selector, *paths = argv
    verify = mode == "verify"
    unless (verify && paths.size == 5) || (mode == "issue" && paths.size == 4)
      raise ArgumentError, "usage: issue|verify Owner#method BEFORE.rb BEFORE.rbs AFTER.rb AFTER.rbs [CERT.lean]"
    end
    inputs = paths.first(4).map { File.binread(_1).force_encoding("UTF-8") }
    pairs = inputs.each_slice(2).map { |source, sig| [selector, source, sig] }
    if verify
      a, b = pairs.map { Arithmetic.parse(*_1) }
    else
      report = Arithmetic.compare(*pairs)
      unless report.fetch(:status) == "equivalent"
        warn JSON.generate(report)
        return 1
      end
      a, b = report.values_at(:before, :after)
    end
    proof = render(selector, a, b)
    if verify && File.binread(paths.last) != proof.b
      warn JSON.generate(status: "mismatch", reason: "certificate differs from regeneration")
      return 1
    end
    replay(proof)
    if verify
      puts JSON.generate(status: "verified", scope: "integer_result", sha256: Digest::SHA256.hexdigest(proof))
    else
      $stdout.write(proof)
    end
    0
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    warn JSON.generate(status: "unsupported", reason: e.message)
    2
  end
end

exit ArithmeticCertificate.cli(ARGV) if $PROGRAM_NAME == __FILE__
