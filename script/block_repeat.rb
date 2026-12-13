# frozen_string_literal: true

require "json"
require "open3"
require "rbs"
require "scarp"
require "tmpdir"

# A block runs its body once per element. Hoisting key() out of map
# records one event for two elements. Leaving it in the block records
# two. A symbol contributes no events either way.
module BlockRepeat
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      attr_reader events: Array[Symbol]
      def initialize: () -> void
      def key: () -> Symbol
      def many: (Array[Hash[Symbol, String]]) -> Array[String]
      def once: (Hash[Symbol, String]) -> String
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

      BODY
    end
  RUBY

  def source(body)
    HEADER.sub("BODY", body)
  end

  def fixtures
    {
      inside: source(<<~RUBY.chomp),
        def many(items)
          items.map do |item|
            item.fetch(key())
          end
        end
        def once(item)
          item.fetch(:tea)
        end
      RUBY
      outside: source(<<~RUBY.chomp),
        def many(items)
          saved = key()
          items.map do |item|
            item.fetch(saved)
          end
        end
        def once(item)
          item.fetch(:tea)
        end
      RUBY
      pure_in: source(<<~RUBY.chomp),
        def many(items)
          items.map do |item|
            item.fetch(:tea)
          end
        end
        def once(item)
          "cup"
        end
      RUBY
      pure_out: source(<<~RUBY.chomp),
        def many(items)
          saved = :tea
          items.map do |item|
            item.fetch(saved)
          end
        end
        def once(item)
          "cup"
        end
      RUBY
      pure_read: source(<<~RUBY.chomp),
        def many(items)
          ["cup"]
        end
        def once(item)
          saved = :tea
          item.fetch(saved)
        end
      RUBY
      pure_written: source(<<~RUBY.chomp)
        def many(items)
          ["cup"]
        end
        def once(item)
          item.fetch(:tea)
        end
      RUBY
    }
  end

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def clause(core, owner, name)
    root = RBS::EnvironmentLoader::DEFAULT_CORE_ROOT
    raise "scarp loaded #{core}, not #{root}" unless File.identical?(core, root.to_s)
    env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
    defs = RBS::DefinitionBuilder.new(env: env).build_instance(RBS::TypeName.parse(owner)).methods.fetch(name).defs
    matches =
      case name
      when :fetch
        defs.select { _1.type.to_s == "(::Hash::_Key key) -> V" }
      when :map
        defs.select { _1.type.to_s.include?("{") && !_1.type.to_s.include?("Enumerator") }
      else
        raise "unsupported method #{name}"
      end
    raise "expected one #{owner}##{name} clause: #{defs.map { _1.type.to_s }.inspect}" unless matches.one?
    chosen = matches.fetch(0)
    { line: chosen.type.location.start_line, type: chosen.type.to_s }
  end

  def calls(text)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "sig"))
      File.write(File.join(dir, "sig", "probe.rbs"), SIGNATURE)
      File.write(File.join(dir, "probe.rb"), text)
      File.write(File.join(dir, "Steepfile"), CONFIG)
      out, err, status = Open3.capture3(scarp_bin, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
      raise err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
      data = JSON.parse(out)
      file = data.fetch("files").find { _1["path"] == "probe.rb" } or raise "scarp did not check probe.rb"
      core = data.fetch("targets").flat_map { _1["libraries"] || [] }.find { _1["name"] == "core" }
      raise "scarp did not name the core library" unless core
      selected = file.fetch("calls").select { %w[map fetch].include?(_1["method_name"]) }
      diagnostics = file.fetch("diagnostics").map { _1.fetch("code") }.sort
      {
        diagnostics: diagnostics,
        calls: selected.map do |raw|
          method = raw.fetch("method_name").to_sym
          owner = method == :map ? "::Array" : "::Hash"
          found = clause(core.fetch("path"), owner, method == :map ? :map : :fetch)
          {
            method: raw.fetch("method_name"), decls: raw.fetch("method_decls"),
            kind: raw.fetch("kind"), return_type: raw.fetch("return_type"),
            argument: raw.dig("arguments", 0, "type"),
            line: found.fetch(:line), type: found.fetch(:type)
          }
        end
      }
    end
  end

  def runtime(text, method, argument)
    runner = <<~RUBY
      tray = Tray.new
      begin
        puts JSON.generate(status: "ok", value: tray.#{method}(#{argument}), events: tray.events)
      rescue => e
        puts JSON.generate(status: "raised", error: e.class.name, message: e.message, events: tray.events)
      end
    RUBY
    stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
    raise stderr unless status.success?
    JSON.parse(stdout)
  end

  def cups(count)
    Array.new(count) { '{ tea: "cup" }' }.join(", ")
  end

  def report
    fixtures.to_h do |name, text|
      row = { scarp: calls(text) }
      if name.start_with?("pure_read", "pure_written")
        row[:one] = runtime(text, "once", '{ tea: "cup" }')
      else
        row[:one] = runtime(text, "many", "[#{cups(1)}]")
        row[:two] = runtime(text, "many", "[#{cups(2)}]")
      end
      [name, row]
    end
  end

  def lean_sample(runtime)
    values = runtime.fetch("value")
    values = [values] unless values.is_a?(Array)
    cups = values.map do |value|
      raise "unsupported value #{value.inspect}" unless value == "cup"
      ".cup"
    end
    events = runtime.fetch("events").map { ".#{_1}" }
    "⟨[#{cups.join(", ")}], [#{events.join(", ")}]⟩"
  end

  def lean(data)
    lines = ["import Rbs.BlockRepeat", "open Rbs.BlockRepeat"]
    {
      inside: [:inside, "inside"],
      outside: [:outside, "outside"],
      pure_in: [:pure, "pureRun"]
    }.each do |name, (label, form)|
      [1, 2].each do |count|
        key = count == 1 ? :one : :two
        lines << "def observed_#{label}_#{count} : Sample := #{lean_sample(data.fetch(name).fetch(key))}"
        lines << "example : #{form} #{count} = observed_#{label}_#{count} := by decide"
      end
    end
    lines << <<~LEAN
      example : observed_inside_1 = observed_outside_1 := by decide
      example : observed_inside_2.values = observed_outside_2.values := by decide
      example : observed_inside_2.events ≠ observed_outside_2.events := by decide
      example : observed_pure_1.events = [] ∧ observed_pure_2.events = [] := by decide
    LEAN
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = BlockRepeat.report
  puts ARGV == ["--lean"] ? BlockRepeat.lean(data) : JSON.pretty_generate(data)
end
