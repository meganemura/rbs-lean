# frozen_string_literal: true

require_relative "use_map"
require "rbconfig"
require "open3"

# This probe asks the CLI about a single endpoint. The policy compares
# two endpoints and inspects *all* explicit clauses in the edited file.
module ValidateUse
  module_function

  SAVED = "use Lib::Gone as Saved"
  EXTRA = {
    unused: [SAVED],
    shadowed: ["use Lib::Gone", UseMapCheck::RENAME],
    combined: [SAVED, UseMapCheck::WILD]
  }.freeze

  def fixture(order, state)
    return UseMapCheck.fixture(order, state) unless EXTRA.key?(order)
    EXTRA.fetch(order).join("\n") + "\n" + UseMapCheck.fixture(:plain, state)
  end

  def validate(text)
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "test.rbs"), text)
      exe = Gem.bin_path("rbs", "rbs", RBS::VERSION)
      out, err, status = Open3.capture3(RbConfig.ruby, exe, "-I", ".", "validate", chdir: dir)
      return :ok if status.success?
      if status.exitstatus == 1
        return :empty_wildcard if err.include?("/environment/use_map.rb:") && err.include?("(KeyError)")
        return :missing if err.include?("RBS::NoTypeFoundError") && err.match?(/Could not find (?:::)?Lib::(Gone|Other)\b/)
      end
      raise "unexpected validator result #{status.inspect}\n#{out}\n#{err}"
    end
  end

  def observe(text)
    row = UseMapCheck.read(text)
    dirs = RBS::Parser.parse_signature(text).fetch(1)
    explicit = dirs.flat_map(&:clauses).grep(RBS::AST::Directives::Use::SingleClause)
      .map { _1.type_name.absolute!.to_s }
    row.merge(explicit:, validation: validate(text))
  end

  def rows
    (UseMapCheck::DIRECTIVES.keys + EXTRA.keys).to_h do |order|
      [order, UseMapCheck::CHILDREN.keys.to_h { |state| [state, observe(fixture(order, state))] }]
    end
  end

  def classify(before, after)
    raise "invalid baseline" unless before[:validation] == :ok && before[:target]
    return after[:validation] unless after[:validation] == :ok
    raise "validated without a declared target" unless after[:target]
    moved = before[:selected] != after[:selected]
    dangling = after[:explicit].any? { !after[:known].include?(_1) }
    return :both if moved && dangling
    return :moved if moved
    dangling ? :dangling : :preserved
  end

  def edits(rows)
    rows.transform_values do |states|
      states.except(:both).transform_values { classify(states.fetch(:both), _1) }
    end
  end

  # Use the original snapshot replay for every row, then exercise the
  # incremental check only when both observed targets exist.
  def lean(rows)
    lines = [UseMapCheck.lean(rows)]
    rows.each do |order, states|
      before = states.fetch(:both)
      states.except(:both).each do |state, row|
        result = classify(before, row)
        next unless row[:validation] == :ok
        name = "#{order}_#{state}"
        explicit = row[:explicit].map { UseMapCheck.lean_path(_1) }.join(", ")
        missing = row[:explicit].reject { row[:known].include?(_1) }.map { UseMapCheck.lean_path(_1) }.join(", ")
        lines << "example : dangling #{name} [#{explicit}] = [#{missing}] := by decide +kernel"
        lines << "example : afterChecks #{order}_both #{name} \"Gone\" [#{explicit}] = #{result == :preserved} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  rows = ValidateUse.rows
  puts ARGV == ["--lean"] ? ValidateUse.lean(rows) :
    JSON.pretty_generate(version: RBS::VERSION, edits: ValidateUse.edits(rows), rows:)
end
