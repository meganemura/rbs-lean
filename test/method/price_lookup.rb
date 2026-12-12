# frozen_string_literal: true

require_relative "../../script/guarded_price"

PROBE, CLIENT, SOURCE, SIG, LEAF, LEAF_SIG = %w[
  probe.rb holiday_probe.rbs price.rb price.rbs holiday.rb holiday.rbs
].map { File.read(File.join(__dir__, "guarded", _1)) }
ROOT = SOURCE.split("class Seasonal").first
ROOT_SIG = SIG.split("class Seasonal").first
EMPTY = "class Seasonal < Discount\nend\n"
OVERRIDE = LEAF.sub("end", "  def price(n)\n    n\n  end\nend")
OVERRIDE_SIG = LEAF_SIG.sub("end", "  def price: (Integer) -> Integer?\nend")
CLASSES = %w[Discount Seasonal Holiday].freeze
cases = 0
[true, false].repeated_permutation(2) do |child, grandchild|
  source = (child ? SOURCE : ROOT + EMPTY) + (grandchild ? OVERRIDE : LEAF)
  signature = (child ? SIG : ROOT_SIG + EMPTY) + (grandchild ? OVERRIDE_SIG : LEAF_SIG)
  env = Module.new
  env.module_eval(source + PROBE)
  # Identify the actual method owner in CRuby and execute every eligible
  # receiver. Names in the checker's report are compared in source order.
  classes = CLASSES.map { env.const_get(_1, false) }
  classes.each_with_index do |base, i|
    client = CLIENT.sub("::Holiday", "::#{CLASSES[i]}")
    report = GuardedPrice.check(PROBE, client, source, signature)
    eligible = classes.select { _1 <= base }
    routes = eligible.map do |klass|
      owner = klass.instance_method(:price).owner
      [CLASSES.fetch(classes.index(klass)), "#{CLASSES.fetch(classes.index(owner))}#price"]
    end
    actual = report.fetch(:methods).map { _1.values_at(:receiver, :selector) }
    abort [routes, report].inspect unless actual == routes
    culprit = nil
    eligible.each do |klass|
      begin
        env::Probe.new.run(klass.new, 0)
      rescue NoMethodError => e
        raise unless e.name == :bit_length && e.receiver.nil?
        culprit ||= klass
      end
      cases += 1
    end
    expected = if culprit
                 name = CLASSES.fetch(classes.index(culprit))
                 w = { selector: "Seasonal#price", amount: 0, result: nil }
                 w[:receiver] = name unless name == "Seasonal"
                 w
               end
    abort report.inspect unless report[:witness] == expected && report[:status] == (culprit ? "unsafe" : "safe")
  end
end
changes = [
  [SOURCE + LEAF, SIG + OVERRIDE_SIG], [SOURCE + OVERRIDE, SIG + LEAF_SIG],
  [SOURCE + LEAF, SIG + LEAF_SIG.sub("Seasonal", "Discount")],
  [SOURCE + LEAF, SIG + LEAF_SIG.sub("end", "  include _Prices\nend")],
  [SOURCE + LEAF, SIG + LEAF_SIG.sub("end", "  alias price other\nend")],
  [SOURCE + LEAF, SIG + LEAF_SIG.sub("end", "  attr_reader price: Integer?\nend")],
  [SOURCE + LEAF + LEAF, SIG + LEAF_SIG], [SOURCE + LEAF, SIG + LEAF_SIG + LEAF_SIG],
  [LEAF + SOURCE, LEAF_SIG + SIG], [ROOT + LEAF, ROOT_SIG + LEAF_SIG],
  [SOURCE.sub("< Discount", "< Holiday") + LEAF, SIG.sub("< Discount", "< Holiday") + LEAF_SIG],
  [SOURCE + LEAF.sub("Seasonal", "Holiday"), SIG + LEAF_SIG.sub("Seasonal", "Holiday")]
]
changes.each do |source, signature|
  abort "no change" if source == SOURCE + LEAF && signature == SIG + LEAF_SIG
  begin
    GuardedPrice.check(PROBE, CLIENT, source, signature)
    abort "accepted invalid hierarchy #{source} #{signature}"
  rescue ArgumentError
    next
  end
end
puts "Price lookup: #{cases} CRuby receiver/owner checks across 12 subtrees and #{changes.size} unsupported inputs."
