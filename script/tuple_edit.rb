# frozen_string_literal: true

require_relative "tuple_store"

module TupleEdit
  module_function

  def effect(report)
    { writes: report.values_at(:prior_index, :index).compact, read: report.fetch(:read_index) }
  end

  def compare(selector, original, proposed, signature, trace: false, guarded: false, restore: false)
    guarded ||= restore
    a, b = [original, proposed].map { TupleStore.from_caller(selector, _1, signature, observe: :consumer, guarded:, restore:) }
    scope = trace ? "writes_array_and_consumer_argument" : "array_and_consumer_argument"
    scope = "nil_guard_writes_and_delivery" if guarded
    scope = "nil_guard_with_restoration" if restore
    evidence = { scope:, before: a, after: b }
    return evidence.merge(status: "baseline_contract") unless a[:status] == "preserved"
    return evidence.merge(status: "proposed_contract") unless b[:status] == "preserved"
    return evidence.merge(status: "writer") unless a[:method] == b[:method]
    return evidence.merge(status: "inputs") unless a[:positions] == b[:positions]
    return evidence.merge(status: "recipient") unless a[:consumer].values_at(:position, :selector) ==
                                                      b[:consumer].values_at(:position, :selector)

    source = Tuples.encode(Scalars.parse(a.fetch(:tuple)))
    request = { id: selector, source:, before: effect(a), after: effect(b) }
    if guarded
      request[:nullable] = a.fetch(:nullable)
      request[:before][:prior] = a.fetch(:writes_before_raise)
      request[:after][:prior] = b.fetch(:writes_before_raise)
    end
    row = oracle([request], "--tuple-edit").first
    same_writes = request[:before][:writes] == request[:after][:writes]
    status = if !row.fetch("ok")
               row.fetch("failed").fetch(0)
             elsif restore && a.fetch(:restore) != b.fetch(:restore)
               "restore_slot"
             elsif trace && !same_writes
               "writes"
             else
               "preserved"
             end
    evidence.merge(status:, same_writes:, check: row)
  end
end

if $PROGRAM_NAME == __FILE__
  trace = ARGV.first == "--trace"
  guarded = ARGV.first == "--guard"
  restore = ARGV.first == "--ensure"
  ARGV.shift if trace || guarded || restore
  abort "Usage: ruby script/tuple_edit.rb [--trace | --guard | --ensure] Owner#method BEFORE.rb AFTER.rb SIGNATURE.rbs" unless ARGV.size == 4
  begin
    selector, *paths = ARGV
    result = TupleEdit.compare(selector, *paths.map { File.read(_1) }, trace:, guarded:, restore:)
    puts JSON.generate(result)
    exit(result[:status] == "preserved" ? 0 : 1)
  rescue SystemCallError, ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
