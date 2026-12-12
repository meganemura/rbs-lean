# frozen_string_literal: true

require_relative "reader"

module GenericArray
  module_function

  def element(type)
    unless type.is_a?(RBS::Types::ClassInstance) && type.name.to_s.delete_prefix("::") == "Array" && type.args.one?
      raise ArgumentError, "expected Array[T]"
    end
    Reader.domain(type.args.first)
  end

  def check(cases)
    requests = cases.map do |c|
      req = c.slice(:id, :access, :index, :minimum)
      req.merge(c.slice(:source, :target).transform_values { element(Scalars.parse(_1)) })
    end
    oracle(requests, "--array")
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    mode, source, target, index = ARGV
    unless (ARGV.size == 3 && %w[read append].include?(mode)) ||
           (ARGV.size == 4 && mode == "assign" && /\A[0-9]+\z/.match?(index))
      raise ArgumentError, "usage: read|append SOURCE TARGET or assign SOURCE TARGET INDEX"
    end
    req = { id: "array", source:, target:, access: mode }
    req[:index] = Integer(index, 10) if index
    row = GenericArray.check([req]).first
    puts JSON.generate(row)
    exit(row.fetch("ok") ? 0 : 1)
  rescue ArgumentError, RBS::ParsingError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
