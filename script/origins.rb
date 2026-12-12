# frozen_string_literal: true

# Shared by adapters that can isolate a prefix of pure local copies.
require_relative "matrix"

module Origins
  module_function

  def copies(statements)
    statements.map do |node|
      unless node.is_a?(Prism::LocalVariableWriteNode) && node.depth.zero? &&
             node.value.is_a?(Prism::LocalVariableReadNode) && node.value.depth.zero?
        raise ArgumentError, "expected a direct copy of a local variable"
      end
      [node.name, node.value.name]
    end
  end

  def positions(parameters, copies, reads)
    names = parameters.map(&:to_s)
    raise ArgumentError, "duplicate parameter" unless names.uniq.size == names.size
    request = { id: "origins", parameters: names, copies: copies.map { _1.map(&:to_s) }, reads: reads.map(&:to_s) }
    row = oracle([request], "--origins").first
    raise ArgumentError, "unbound local variable" unless row.fetch("ok")
    row.fetch("positions")
  end
end
