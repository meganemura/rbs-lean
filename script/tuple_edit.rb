# frozen_string_literal: true

require_relative "tuple_store"

module TupleEdit
  module_function

  def effect(report)
    { writes: report.values_at(:prior_index, :index).compact, read: report.fetch(:read_index) }
  end

  def compare(selector, original, proposed, signature)
    a, b = [original, proposed].map { TupleStore.from_caller(selector, _1, signature, observe: :consumer) }
    evidence = { scope: "array_and_consumer_argument", before: a, after: b }
    return evidence.merge(status: "baseline_contract") unless a[:status] == "preserved"
    return evidence.merge(status: "proposed_contract") unless b[:status] == "preserved"
    return evidence.merge(status: "writer") unless a[:method] == b[:method]
    return evidence.merge(status: "inputs") unless a[:positions] == b[:positions]
    return evidence.merge(status: "recipient") unless a[:consumer].values_at(:position, :selector) ==
                                                      b[:consumer].values_at(:position, :selector)

    source = Tuples.encode(Scalars.parse(a.fetch(:tuple)))
    request = { id: selector, source:, before: effect(a), after: effect(b) }
    row = oracle([request], "--tuple-edit").first
    evidence.merge(status: row.fetch("ok") ? "preserved" : "origins", check: row)
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/tuple_edit.rb Owner#method BEFORE.rb AFTER.rb SIGNATURE.rbs" unless ARGV.size == 4
  begin
    selector, *paths = ARGV
    result = TupleEdit.compare(selector, *paths.map { File.read(_1) })
    puts JSON.generate(result)
    exit(result[:status] == "preserved" ? 0 : 1)
  rescue SystemCallError, ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
