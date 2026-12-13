# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "rbs"
require "scarp"
require "tmpdir"

# extract-local and inline-local keep both calls. Each program names
# the calls it makes. A # $ comment is that call's explicit type
# arguments, and a call without one is an omission of that program.
module TypeArgumentInventory
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      def initialize: () -> void
      def events: () -> Array[Symbol]
      def pick: [T] () -> Symbol
      def use: [T] (untyped) -> untyped
      def value: () -> untyped
    end
  RBS

  CONFIG = <<~RUBY
    target :app do
      signature "sig"
      check "probe.rb"
    end
  RUBY

  BEFORE = <<~RUBY
    class Tray
      def initialize
        @events = []
      end
      def events = @events
      def pick
        @events << :pick
        :tea
      end
      def use(value)
        @events << :use
        value
      end
      def value
        use( # $ Symbol
          pick() # $ String
        )
      end
    end
  RUBY

  EXTRACTED = <<~RUBY
    class Tray
      def initialize
        @events = []
      end
      def events = @events
      def pick
        @events << :pick
        :tea
      end
      def use(value)
        @events << :use
        value
      end
      def value
        saved = pick() # $ String
        use( # $ Symbol
          saved
        )
      end
    end
  RUBY

  COLLAPSED = <<~RUBY
    class Tray
      def initialize
        @events = []
      end
      def events = @events
      def pick
        @events << :pick
        :tea
      end
      def use(value)
        @events << :use
        value
      end
      def value
        use(pick()) # $ String
      end
    end
  RUBY

  NAMES = %w[use pick].freeze

  def scarp_bin
    path = ENV["SCARP"]
    return path if path && File.executable?(path)
    Scarp.executable
  end

  def each_node(node, &visit)
    return unless node.is_a?(Prism::Node)
    visit.call(node)
    node.compact_child_nodes.each { each_node(_1, &visit) }
  end

  # The comment after a finished call belongs to the call that ends
  # immediately before it. A comment still inside the arguments belongs
  # to the call whose selector shares that line.
  def owner_of(calls, comment)
    finished = calls.select { _1.location.end_offset <= comment.fetch(:offset) }
    chosen = finished.max_by { _1.location.end_offset }
    return chosen if chosen && chosen.location.end_line == comment.fetch(:line)
    open = calls.select do |call|
      call.message_loc.start_line == comment.fetch(:line) &&
        call.location.start_offset <= comment.fetch(:offset) &&
        call.location.end_offset > comment.fetch(:offset)
    end
    open.min_by { _1.location.start_offset }
  end

  def applications(text)
    parsed = Prism.parse(text)
    raise parsed.errors.inspect unless parsed.success?
    calls = []
    each_node(parsed.value) { |node| calls << node if node.is_a?(Prism::CallNode) && NAMES.include?(node.name.to_s) }
    comments = parsed.comments.filter_map do |comment|
      body = comment.location.slice
      next unless body.match?(/\A#\s*\$\s*/)
      types = body.sub(/\A#\s*\$\s*/, "").split(",").map(&:strip)
      types.each { |type| RBS::Parser.parse_type(type) }
      { offset: comment.location.start_offset, line: comment.location.start_line, types: types }
    end
    owned = {}
    comments.each do |comment|
      call = owner_of(calls, comment) or raise "comment has no call: #{comment.inspect}"
      name = call.name.to_s
      raise "two comments on #{name}" if owned.key?(name)
      owned[name] = comment.fetch(:types)
    end
    names = calls.map { _1.name.to_s }
    raise "call names: #{names.inspect}" unless names.tally.keys.sort == NAMES.sort
    raise "a name is used twice: #{names.inspect}" unless names.uniq.size == names.size
    NAMES.map { |name| [name, owned[name]] }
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
      selected = file.fetch("calls").select { NAMES.include?(_1["method_name"]) }
      {
        diagnostics: file.fetch("diagnostics").map { _1.fetch("code") }.sort,
        calls: selected.map do |raw|
          {
            method: raw.fetch("method_name"), decls: raw.fetch("method_decls"),
            kind: raw.fetch("kind"), return_type: raw.fetch("return_type"),
            argument: raw.dig("arguments", 0, "type")
          }
        end
      }
    end
  end

  def runtime(text)
    runner = <<~RUBY
      tray = Tray.new
      puts JSON.generate(value: tray.value, events: tray.events)
    RUBY
    stdout, stderr, status = Open3.capture3(Gem.ruby, "-rjson", "-e", text + "\n" + runner)
    raise stderr unless status.success?
    JSON.parse(stdout)
  end

  def rows_of(text)
    applications(text)
  end

  def report
    { before: BEFORE, extracted: EXTRACTED, collapsed: COLLAPSED }.to_h do |name, text|
      [name, { rows: rows_of(text), scarp: calls(text), ruby: runtime(text) }]
    end
  end

  def request(id, before_calls, after_calls, links, before, after)
    {
      id: id, beforeCalls: before_calls, afterCalls: after_calls, links: links,
      before: before, after: after
    }
  end

  def lean_rows(rows)
    body = rows.map do |name, types|
      if types.nil?
        "(\"#{name}\", none)"
      else
        quoted = types.map { |type| "\"#{type}\"" }.join(", ")
        "(\"#{name}\", some [#{quoted}])"
      end
    end
    "[#{body.join(", ")}]"
  end

  def lean(data)
    <<~LEAN
      import Rbs.TypeArgumentInventory
      open Rbs.TypeArgumentInventory
      def observed_before : List Row := #{lean_rows(data.fetch(:before).fetch(:rows))}
      def observed_extracted : List Row := #{lean_rows(data.fetch(:extracted).fetch(:rows))}
      def observed_collapsed : List Row := #{lean_rows(data.fetch(:collapsed).fetch(:rows))}
      example : observed_before = roundRows := by decide
      example : observed_extracted = roundRows := by decide
      example : judge roundCalls roundCalls roundLinks observed_before observed_extracted = .preserved := by decide
      example : judge roundCalls roundCalls roundLinks observed_extracted observed_before = .preserved := by decide
      example : observed_collapsed = [("use", some ["String"]), ("pick", none)] := by decide
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentInventory.report
  puts ARGV == ["--lean"] ? TypeArgumentInventory.lean(data) : JSON.pretty_generate(data)
end
