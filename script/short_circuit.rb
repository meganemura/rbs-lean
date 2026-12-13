# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "rbs"
require "scarp"
require "tmpdir"

# `&&` and `||` skip their right operand. Tydy refuses to hoist either
# an effectful call or a symbol out of that operand, and writes the same
# symbol when the fetch is not under a short-circuit operator.
module ShortCircuit
  module_function

  OPERATOR = <<~RBS
    class Tray
      @events: Array[Symbol]
      attr_reader events: Array[Symbol]
      def initialize: () -> void
      def key: () -> Symbol
      def value: (bool flag, Hash[Symbol, String] item) -> (bool | String)
    end
  RBS

  PLAIN = <<~RBS
    class Tray
      @events: Array[Symbol]
      attr_reader events: Array[Symbol]
      def initialize: () -> void
      def key: () -> Symbol
      def value: (Hash[Symbol, String] item) -> String
    end
  RBS

  CONFIG = <<~RUBY
    target :app do
      signature "sig"
      check "probe.rb"
    end
  RUBY

  HEADER = <<~'RUBY'
    class Tray
      attr_reader :events
      def initialize
        @events = []
      end

      def key
        @events << :key
        :tea
      end

      def value(PARAMS)
        BODY
      end
    end
  RUBY

  def source(params, body, signature)
    [HEADER.sub("PARAMS", params).sub("BODY", body), signature]
  end

  def fixtures
    effect_and = source("flag, item", "flag && item.fetch(key())", OPERATOR)
    symbol_and = source("flag, item", "flag && item.fetch(:tea)", OPERATOR)
    effect_or = source("flag, item", "flag || item.fetch(key())", OPERATOR)
    symbol_or = source("flag, item", "flag || item.fetch(:tea)", OPERATOR)
    plain = source("item", "item.fetch(:tea)", PLAIN)
    {
      and_key: effect_and,
      and_forced: [effect_and[0].sub("    flag && item.fetch(key())", "    saved = key()\n    flag && item.fetch(saved)"), OPERATOR],
      and_sym: symbol_and,
      and_pure: [symbol_and[0].sub("    flag && item.fetch(:tea)", "    saved = :tea\n    flag && item.fetch(saved)"), OPERATOR],
      or_key: effect_or,
      or_forced: [effect_or[0].sub("    flag || item.fetch(key())", "    saved = key()\n    flag || item.fetch(saved)"), OPERATOR],
      or_sym: symbol_or,
      or_pure: [symbol_or[0].sub("    flag || item.fetch(:tea)", "    saved = :tea\n    flag || item.fetch(saved)"), OPERATOR],
      plain: plain,
      plain_saved: [plain[0].sub("    item.fetch(:tea)", "    saved = :tea\n    item.fetch(saved)"), PLAIN]
    }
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

  def fetch_call(text, signature)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), signature)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), CONFIG)
      out, err, status = Open3.capture3(scarp_bin, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
      raise err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
      data = JSON.parse(out)
      file = data.fetch("files").find { _1["path"] == "probe.rb" } or raise "scarp did not check probe.rb"
      calls = file.fetch("calls").select { _1["method_name"] == "fetch" }
      raise "expected one fetch from scarp: #{calls.inspect}" unless calls.one?
      raw = calls.fetch(0)
      core = data.fetch("targets").flat_map { _1["libraries"] || [] }.find { _1["name"] == "core" }
      raise "scarp did not name the core library" unless core
      unless raw["kind"] == "typed" && raw["method_decls"] == ["::Hash#fetch"] &&
          raw["receiver_type"] == "::Hash[::Symbol, ::String]" && raw["return_type"] == "::String" &&
          raw["block_pass"].nil?
        raise "unexpected scarp fetch: #{raw.inspect}"
      end
      clause = fetch_clause(core.fetch("path"))
      {
        argument: raw.dig("arguments", 0, "type"), expression: raw.fetch("return_type"),
        line: clause.fetch(:line), type: clause.fetch(:type),
        diagnostics: file.fetch("diagnostics").map { _1.fetch("code") }.sort
      }
    end
  end

  def runtime(text, arguments)
    runner = <<~RUBY
      tray = Tray.new
      begin
        puts JSON.generate(status: "ok", value: tray.value(#{arguments}), events: tray.events)
      rescue => e
        puts JSON.generate(status: "raised", error: e.class.name, message: e.message, events: tray.events)
      end
    RUBY
    stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
    raise stderr unless status.success?
    JSON.parse(stdout)
  end

  def report
    fixtures.to_h do |name, (text, signature)|
      row = { call: fetch_call(text, signature) }
      if name.start_with?("plain")
        row[:present] = runtime(text, '{ tea: "cup" }')
      else
        row[:false] = runtime(text, 'false, { tea: "cup" }')
        row[:true] = runtime(text, 'true, { tea: "cup" }')
      end
      [name, row]
    end
  end

  def lean_pair(runtime)
    result =
      case runtime.fetch("value")
      when true then ".stop true"
      when false then ".stop false"
      when "cup" then ".cup"
      else raise "unsupported result #{runtime.inspect}"
      end
    events = runtime.fetch("events").map { ".#{_1}" }
    "(#{result}, [#{events.join(", ")}])"
  end

  FORMS = {
    and_key: "original .and false .effect",
    and_forced: "hoisted .and false .effect",
    and_sym: "original .and false .pure",
    and_pure: "hoisted .and false .pure",
    or_key: "original .or true .effect",
    or_forced: "hoisted .or true .effect",
    or_sym: "original .or true .pure",
    or_pure: "hoisted .or true .pure"
  }.freeze

  EVALS = {
    and_key: "original .and true .effect",
    and_forced: "hoisted .and true .effect",
    and_sym: "original .and true .pure",
    and_pure: "hoisted .and true .pure",
    or_key: "original .or false .effect",
    or_forced: "hoisted .or false .effect",
    or_sym: "original .or false .pure",
    or_pure: "hoisted .or false .pure"
  }.freeze

  def lean(data)
    lines = ["import Rbs.ShortCircuit", "open Rbs.ShortCircuit"]
    FORMS.each do |name, form|
      row = data.fetch(name)
      skip_key = name.start_with?("or_") ? :true : :false
      eval_key = name.start_with?("or_") ? :false : :true
      lines << "def observed_#{name}_skip : Result × Trace := #{lean_pair(row.fetch(skip_key))}"
      lines << "example : #{form} [] = observed_#{name}_skip := by decide"
      lines << "def observed_#{name}_eval : Result × Trace := #{lean_pair(row.fetch(eval_key))}"
      lines << "example : #{EVALS.fetch(name)} [] = observed_#{name}_eval := by decide"
    end
    lines << <<~LEAN
      example : observed_and_key_skip.1 = observed_and_forced_skip.1 := by decide
      example : observed_and_key_skip.2 ≠ observed_and_forced_skip.2 := by decide
      example : observed_and_sym_skip = observed_and_pure_skip := by decide
      example : observed_and_sym_eval = observed_and_pure_eval := by decide
      example : observed_or_key_skip.1 = observed_or_forced_skip.1 := by decide
      example : observed_or_key_skip.2 ≠ observed_or_forced_skip.2 := by decide
      example : observed_or_sym_skip = observed_or_pure_skip := by decide
      example : observed_or_sym_eval = observed_or_pure_eval := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = ShortCircuit.report
  puts ARGV == ["--lean"] ? ShortCircuit.lean(data) : JSON.pretty_generate(data)
end
