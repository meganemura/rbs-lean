# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "rbs"
require "scarp"
require "tmpdir"

# Two pick calls are different sites. The symbol each receives is the
# identity. The method name is not. Copying one call's type arguments
# onto the other leaves the Ruby result and changes the inventory.
module TypeArgumentRole
  module_function

  SIGNATURE = <<~RBS
    class Tray
      @events: Array[Symbol]
      def initialize: () -> void
      def events: () -> Array[Symbol]
      def pick: [T] (Symbol, ?Symbol?) -> Symbol
      def use: (Symbol) -> Symbol
      def value: () -> Symbol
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
      def pick(role, value = nil)
        @events << role
        value || role
      end
      def use(value)
        @events << :used
        value
      end
      def value
        pick(:outer, # $ Symbol
          pick(:inner) # $ String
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
      def pick(role, value = nil)
        @events << role
        value || role
      end
      def use(value)
        @events << :used
        value
      end
      def value
        saved = pick(:inner) # $ String
        pick(:outer, # $ Symbol
          saved
        )
      end
    end
  RUBY

  ROLES = %w[outer inner].freeze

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

  def picks(root)
    found = []
    each_node(root) do |node|
      next unless node.is_a?(Prism::CallNode) && node.name == :pick
      label = node.arguments&.arguments&.first
      raise "pick has no symbol role" unless label.is_a?(Prism::SymbolNode)
      found << [node, label.unescaped]
    end
    found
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
    calls = picks(parsed.value)
    comments = parsed.comments.filter_map do |comment|
      body = comment.location.slice
      next unless body.match?(/\A#\s*\$\s*/)
      types = body.sub(/\A#\s*\$\s*/, "").split(",").map(&:strip)
      types.each { |type| RBS::Parser.parse_type(type) }
      { offset: comment.location.start_offset, line: comment.location.start_line, types: types }
    end
    owned = {}
    comments.each do |comment|
      call = owner_of(calls.map(&:first), comment) or raise "comment has no call"
      role = calls.assoc(call)&.last or raise "comment is not on a pick"
      raise "two comments on #{role}" if owned.key?(role)
      owned[role] = comment.fetch(:types)
    end
    roles = calls.map(&:last)
    raise "roles: #{roles.inspect}" unless roles.sort == ROLES.sort
    ROLES.map { |role| [role, owned[role]] }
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
      selected = file.fetch("calls").select { _1["method_name"] == "pick" }
      {
        diagnostics: file.fetch("diagnostics").map { _1.fetch("code") }.sort,
        calls: selected.map do |raw|
          {
            decls: raw.fetch("method_decls"), kind: raw.fetch("kind"),
            return_type: raw.fetch("return_type"),
            arguments: (raw["arguments"] || []).map { _1["type"] }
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

  def copied
    BEFORE.sub("pick(:inner) # $ String", "pick(:inner) # $ Symbol")
  end

  def report
    { before: BEFORE, extracted: EXTRACTED, copied: copied }.to_h do |name, text|
      [name, { rows: applications(text), scarp: calls(text), ruby: runtime(text) }]
    end
  end

  def lean_rows(rows)
    body = rows.map do |role, types|
      if types.nil?
        "(\"#{role}\", none)"
      else
        quoted = types.map { |type| "\"#{type}\"" }.join(", ")
        "(\"#{role}\", some [#{quoted}])"
      end
    end
    "[#{body.join(", ")}]"
  end

  def lean(data)
    <<~LEAN
      import Rbs.TypeArgumentRole
      open Rbs.TypeArgumentRole Rbs.TypeArgumentInventory
      def observed_before : List Row := #{lean_rows(data.fetch(:before).fetch(:rows))}
      def observed_extracted : List Row := #{lean_rows(data.fetch(:extracted).fetch(:rows))}
      def observed_copied : List Row := #{lean_rows(data.fetch(:copied).fetch(:rows))}
      example : observed_before = roleRows := by decide
      example : observed_extracted = roleRows := by decide
      example : observed_copied = copiedRows := by decide
      example : judge roleCalls roleCalls roleLinks observed_before observed_extracted = .preserved := by decide
      example : judge roleCalls roleCalls methodLinks observed_before observed_before = .coverage := by decide
      example : judge roleCalls roleCalls roleLinks observed_before observed_copied = .different "inner" "inner" (some ["String"]) (some ["Symbol"]) := by decide
    LEAN
  end
end

if $PROGRAM_NAME == __FILE__
  data = TypeArgumentRole.report
  puts ARGV == ["--lean"] ? TypeArgumentRole.lean(data) : JSON.pretty_generate(data)
end
