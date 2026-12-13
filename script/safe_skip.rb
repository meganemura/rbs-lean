# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "rbs"
require "scarp"
require "tmpdir"

# Safe navigation skips arguments when the receiver is nil. Tydy refuses
# to hoist key() across that guard and writes the hoist of a symbol.
module SafeSkip
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      attr_reader events: Array[Symbol]
      def initialize: () -> void
      def key: () -> Symbol
      def value: (Hash[Symbol, String]?) -> String?
    end
  RBS

  CONFIG = <<~RUBY
    target :app do
      signature "sig"
      check "probe.rb"
    end
  RUBY

  SOURCE = <<~'RUBY'
    class Tray
      attr_reader :events
      def initialize
        @events = []
      end

      def key
        @events << :key
        :tea
      end

      def value(item)
        BODY
      end
    end
  RUBY

  def fixtures
    # Tydy refuses the effectful argument and writes the symbol control.
    effect = SOURCE.sub("BODY", "item&.fetch(key())")
    symbol = SOURCE.sub("BODY", "item&.fetch(:tea)")
    {
      effect: effect,
      forced: effect.sub("    item&.fetch(key())", "    saved = key()\n    item&.fetch(saved)"),
      symbol: symbol,
      extracted: symbol.sub("    item&.fetch(:tea)", "    saved = :tea\n    item&.fetch(saved)")
    }
  end

  def view(text)
    tree = Prism.parse(text).value
    method = tree.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :value }
    nodes = method.body.body
    call = nodes.last
    raise "unsupported fetch" unless call.is_a?(Prism::CallNode) && call.name == :fetch && call.safe_navigation?
    argument = call.arguments.arguments.fetch(0)
    mode =
      case argument
      when Prism::CallNode
        raise "different original argument" unless nodes.size == 1 && argument.name == :key && argument.receiver.nil?
        :effect
      when Prism::SymbolNode
        raise "different symbol" unless nodes.size == 1 && argument.unescaped == "tea"
        :symbol
      when Prism::LocalVariableReadNode
        assignment = nodes.first
        unless nodes.size == 2 && assignment.is_a?(Prism::LocalVariableWriteNode) && assignment.name == argument.name
          raise "different extracted argument"
        end
        case assignment.value
        when Prism::CallNode
          raise "different key call" unless assignment.value.name == :key && assignment.value.receiver.nil?
          :forced
        when Prism::SymbolNode
          raise "different saved symbol" unless assignment.value.unescaped == "tea"
          :extracted
        else raise "unsupported saved value"
        end
      else raise "unsupported fetch argument"
      end
    mode
  end

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def fetch_clause(core)
    root = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT
    raise "scarp loaded #{core}, not #{root}" unless File.identical?(core, root.to_s)
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    defs = RBS::DefinitionBuilder.new(env: env).build_instance(RBS::TypeName.parse("::Hash")).methods[:fetch].defs
    wanted = "(::Hash::_Key key) -> V"
    matches = defs.select { _1.type.to_s == wanted }
    raise "expected one single-key Hash#fetch" unless matches.one?
    clause = matches.fetch(0)
    { line: clause.type.location.start_line, type: clause.type.to_s }
  end

  def indexing_call(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), CONFIG)
      out, err, status = Open3.capture3(scarp_bin, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
      raise err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
      data = JSON.parse(out)
      file = data.fetch("files").find { _1["path"] == "probe.rb" } or raise "scarp did not check probe.rb"
      calls = file.fetch("calls").select { _1["method_name"] == "fetch" }
      raise "expected one fetch from scarp" unless calls.one?
      raw = calls.fetch(0)
      core = data.fetch("targets").flat_map { _1["libraries"] || [] }.find { _1["name"] == "core" }
      raise "scarp did not name the core library" unless core
      unless raw["kind"] == "typed" && raw["method_decls"] == ["::Hash#fetch"] &&
          raw["receiver_type"] == "::Hash[::Symbol, ::String]" &&
          raw["return_type"] == "(::String | nil)" && raw["block_pass"].nil?
        raise "unexpected scarp fetch: #{raw.inspect}"
      end
      clause = fetch_clause(core.fetch("path"))
      {
        kind: raw.fetch("kind"), decls: raw.fetch("method_decls"),
        argument: raw.dig("arguments", 0, "type"), expression: raw.fetch("return_type"),
        line: clause.fetch(:line), type: clause.fetch(:type),
        diagnostics: file.fetch("diagnostics").map { _1.fetch("code") }.sort
      }
    end
  end

  def runtime(text, item)
    runner = <<~RUBY
      tray = Tray.new
      item = #{item}
      begin
        puts JSON.generate(status: "ok", value: tray.value(item), events: tray.events)
      rescue => e
        puts JSON.generate(status: "raised", error: e.class.name, message: e.message, events: tray.events)
      end
    RUBY
    stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
    raise stderr unless status.success?
    JSON.parse(stdout)
  end

  def report
    fixtures.to_h do |name, text|
      [name, { mode: view(text), call: indexing_call(text),
               nil: runtime(text, "nil"), present: runtime(text, '{ tea: "cup" }') }]
    end
  end

  def lean_result(runtime)
    value = runtime.fetch("value")
    outcome = value.nil? ? "none" : "(some #{value.dump})"
    events = runtime.fetch("events").map { ".#{_1}" }
    "⟨#{outcome}, [#{events.join(", ")}]⟩"
  end

  def lean_form(name)
    {
      effect: "original .absent effectArg",
      forced: "hoisted .absent effectArg",
      symbol: "original .absent symbolArg",
      extracted: "hoisted .absent symbolArg"
    }.fetch(name)
  end

  def lean(data)
    lines = ["import Rbs.SafeSkip", "open Rbs.SafeSkip"]
    data.each do |name, row|
      lines << "def observed_#{name}_nil : Seen := #{lean_result(row.fetch(:nil))}"
      lines << "example : see (#{lean_form(name)} []) = observed_#{name}_nil := by decide"
      present = name == :forced || name == :extracted ? "hoisted" : "original"
      argument = name == :symbol || name == :extracted ? "symbolArg" : "effectArg"
      lines << "def observed_#{name}_present : Seen := #{lean_result(row.fetch(:present))}"
      lines << "example : see (#{present} .present #{argument} []) = observed_#{name}_present := by decide"
    end
    lines << <<~LEAN
      example : observed_effect_nil.value = observed_forced_nil.value := by decide
      example : observed_effect_nil.events ≠ observed_forced_nil.events := by decide
      example : observed_symbol_nil = observed_extracted_nil := by decide
      example : observed_symbol_present = observed_extracted_present := by decide
      example : observed_effect_present = observed_forced_present := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = SafeSkip.report
  puts ARGV == ["--lean"] ? SafeSkip.lean(data) : JSON.pretty_generate(data)
end
