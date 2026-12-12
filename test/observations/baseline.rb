# frozen_string_literal: true

# Pinned external observations for this finite matrix. These describe
# implementations and are deliberately separate from the Lean specification.
module Baseline
  module_function

  def fields(type)
    type.fetch(:fields) { { id: type } }
  end

  # Steep 2.1.0 rejected scalar mismatches and narrowing nil, even for
  # optional fields. Its decisions were insensitive to requiredness here.
  def steep!(cases, rejected)
    ids = cases.map { _1.fetch(:id) }
    raise "duplicate or unknown Steep diagnostic" unless rejected.uniq == rejected && (rejected - ids).empty?
    cases.each do |c|
      target = fields(c.fetch(:target))
      expected = fields(c.fetch(:source)).all? do |key, from|
        to = target.fetch(key)
        from.fetch(:type, "Integer") == to.fetch(:type, "Integer") &&
          (!from.fetch(:nullable) || to.fetch(:nullable))
      end
      actual = !rejected.include?(c.fetch(:id))
      next if actual == expected

      raise "Steep 2.1.0 changed for #{c.inspect}: expected acceptance #{expected}, got #{actual}"
    end
  end

  # RBS::Test 4.2.0 looked up required keys with [] and skipped optional
  # fields. The test inputs are plain hashes with nil as their default.
  def runtime!(type, required, nullable, row, actual)
    klass = { "Integer" => Integer, "String" => String }.fetch(type)
    expected = !required || row[:id].is_a?(klass) || (nullable && row[:id].nil?)
    return if actual == expected

    raise "RBS::Test 4.2.0 changed for #{[type, required, nullable, row].inspect}: expected #{expected}, got #{actual}"
  end
end
