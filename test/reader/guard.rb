# frozen_string_literal: true

# Compare the actual Ruby evaluation patterns, including number of reads.
# The caller records a forwarded nil as [nil], distinct from a skipped call.
def trace(values, capture:)
  reads = 0
  calls = []
  read = lambda do
    value = values.fetch(reads)
    reads += 1
    value
  end
  if capture
    value = read.call
    calls << value if value
  else
    calls << read.call if read.call
  end
  [calls, reads]
end

values = [nil, 0, 1, "", "paid"]
values.product(values).each do |first, second|
  captured = trace([first, second], capture: true)
  repeated = trace([first, second], capture: false)
  abort captured.inspect unless captured == [first.nil? ? [] : [first], 1]
  abort repeated.inspect unless repeated == (first.nil? ? [[], 1] : [[second], 2])
end

# A second read can invalidate the guard, or return equal contents in
# a fresh mutable object. Scalar membership cannot observe object identity.
abort unless trace(["paid", nil], capture: false) == [[nil], 2]
distinct = [+"paid", +"paid"]
captured = trace(distinct, capture: true)
repeated = trace(distinct, capture: false)
abort unless captured.first == repeated.first && !captured.first.first.equal?(repeated.first.first)
puts "CRuby: 25 guarded read pairs, repeated nil and fresh strings."
