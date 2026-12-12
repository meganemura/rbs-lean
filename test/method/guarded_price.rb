# frozen_string_literal: true

require_relative "diagnostics"
require_relative "../../script/guarded_price"

PROBE, CLIENT_SIG, METHODS, SIG = %w[probe.rb probe.rbs price.rb price.rbs].map do |file|
  File.read(File.join(__dir__, "guarded", file))
end
BASE, BASE_SIG = [METHODS, SIG].map { _1.split("class Seasonal").first }
STRICT = PROBE.sub("n < 0", "n <= 0")
FAILED = { selector: "Seasonal#price", amount: 0, result: nil }

def static(probe, client_sig: CLIENT_SIG, methods: METHODS, sig: SIG)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/price.rbs", sig + client_sig)
    File.write("#{dir}/probe.rb", probe)
    File.write("#{dir}/price.rb", methods)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'price.rb', 'probe.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    line = probe.lines.index { _1.include?(".bit_length") } + 1
    expected = [["probe.rb", line, "Ruby::NoMethod"]]
    abort "#{steep} #{scarp}" unless steep == expected && scarp == expected
  end
end

only_base = GuardedPrice.check(PROBE, CLIENT_SIG, BASE, BASE_SIG)
abort only_base.inspect unless only_base.fetch(:status) == "safe" && only_base[:methods].one?
[PROBE, STRICT].each do |probe|
  report = GuardedPrice.check(probe, CLIENT_SIG, METHODS, SIG)
  strict = probe == STRICT
  abort report.inspect unless report.fetch(:status) == (strict ? "safe" : "unsafe") &&
    report[:witness] == (strict ? nil : FAILED) && report.dig(:site, :call, :selector) == "Discount#price" &&
    report.dig(:sha256, :caller) == Digest::SHA256.hexdigest(probe)
  env = Module.new
  env.module_eval(METHODS + probe)
  caller = env::Probe.new
  [env::Discount, env::Seasonal].each do |klass|
    [-10**40, -1, 0, 1, 10**40].each do |n|
      owners = []
      trace = TracePoint.new(:call) { |e| owners << e.defined_class if e.method_id == :price }
      actual = begin
        trace.enable { caller.run(klass.new, n) }
      rescue NoMethodError => e
        raise unless e.name == :bit_length && e.receiver.nil?
        :nil_result
      end
      reaches = strict ? n.positive? : n >= 0
      expected = n.positive? ? (n + 1).bit_length : 0
      expected = :nil_result if reaches && n.zero? && klass == env::Seasonal
      abort [owners, n, actual].inspect unless owners == (reaches ? [klass] : []) && actual == expected
    end
  end
  static(probe)
end
reversed = GuardedPrice.check(PROBE.sub("(discount, n)", "(n, discount)"),
                              CLIENT_SIG.sub("::Discount, Integer", "Integer, ::Discount"), METHODS, SIG)
abort reversed.inspect unless reversed.dig(:site, :amount, :position) == 0 && reversed[:witness] == FAILED

original = [PROBE, CLIENT_SIG, METHODS, SIG]
changes = [
  [PROBE.sub("n < 0", "discount < 0"), PROBE.sub("price(n)", "price(discount)"),
   PROBE.sub("price(n)", "price(n + 1)"), PROBE.sub("discount.price", "n = -1; discount.price"),
   PROBE.sub("discount.price", "discount&.price"), PROBE.sub(".bit_length", "&.bit_length"),
   PROBE.sub("return 0", "return nil"), PROBE.sub("n < 0", "n < 1"),
   PROBE.sub(".bit_length", ".odd?"), PROBE.sub(".price(n)", ".price(n) {}"), PROBE + PROBE],
  [CLIENT_SIG.sub("::Discount", "Discount"), CLIENT_SIG.sub("::Discount", "untyped"),
   CLIENT_SIG.sub("::Discount", "::Unknown"), CLIENT_SIG.sub(", Integer", ", Integer?"),
   CLIENT_SIG.sub("-> Integer", "-> String"), CLIENT_SIG + CLIENT_SIG],
  [BASE, METHODS + BASE, METHODS.sub("< Discount", "< Other"), METHODS.sub("< Discount", ""),
   METHODS.sub("n <= 0", "n <= 1"), METHODS.sub("n + 1", "side_effect"), METHODS + PROBE,
   METHODS.sub("def price(n)", "def other(n)")],
  [BASE_SIG, SIG + BASE_SIG, SIG.sub("< Discount", "< Other"), SIG.sub("< Discount", ""),
   SIG.gsub("Integer?", "untyped"), SIG.sub("class Seasonal", "class Promo")]
]
changes.each_with_index do |values, index|
  values.each do |replacement|
    abort "unchanged mutation" if replacement == original[index]
    args = original.dup
    args[index] = replacement
    begin
      GuardedPrice.check(*args)
      abort "accepted invalid input #{replacement}"
    rescue ArgumentError
      next
    end
  end
end
puts "Guarded price: Seasonal#price(0) broke the nonnegative caller. Positive guard excluded it."
puts "20 CRuby dispatch traces, #{changes.flatten.size} rejections. Steep and Scarp warned on both callers."

Dir.mktmpdir do |dir|
  paths = %w[probe.rb probe.rbs price.rb price.rbs].zip(original).map do |name, data|
    path = File.join(dir, name)
    File.write(path, data)
    path
  end
  command = [Gem.ruby, File.expand_path("../../script/guarded_price.rb", __dir__), *paths]
  [[PROBE, "unsafe", 1], [STRICT, "safe", 0], [PROBE.sub("n < 0", "discount < 0"), "unsupported", 2]].each do |code, tag, rc|
    File.write(paths.first, code)
    out, status = Open3.capture2(*command)
    parsed = JSON.parse(out, symbolize_names: true)
    abort out unless parsed[:status] == tag && status.exitstatus == rc &&
                     parsed[:witness] == (rc == 1 ? FAILED : nil) &&
                     (rc == 2 ? parsed.key?(:reason) : parsed[:sha256][:caller] == Digest::SHA256.hexdigest(code))
  end
end

SAVED, REBOUND, COPIES_SIG = %w[saved.rb rebound.rb copies.rbs].map do |file|
  File.read(File.join(__dir__, "guarded", file))
end
abort "expected only the final read to change" unless SAVED.sub("price(saved)", "price(n)") == REBOUND
stale = { selector: "Discount#price", amount: -1, result: nil, inputs: { n: 0, other: -1 } }
[SAVED, REBOUND].each do |source|
  saved = source == SAVED
  report = GuardedPrice.check(source, COPIES_SIG, BASE, BASE_SIG)
  abort report.inspect unless report[:status] == (saved ? "safe" : "unsafe") &&
    report.dig(:site, :amount, :position) == (saved ? 1 : 2) &&
    report[:witness] == (saved ? nil : stale)
  strict = GuardedPrice.check(source.sub("n < 0", "n <= 0"), COPIES_SIG, METHODS, SIG)
  expected = FAILED.merge(inputs: { n: 1, other: 0 })
  abort strict.inspect unless strict[:status] == (saved ? "safe" : "unsafe") &&
    strict[:witness] == (saved ? nil : expected)
  env = Module.new
  env.module_eval(BASE + source)
  caller = env::Probe.new
  values = [-10**30, -1, 0, 1, 10**30]
  values.product(values).each do |n, other|
    passed = []
    trace = TracePoint.new(:call) do |event|
      if event.defined_class == env::Discount && event.method_id == :price
        passed << event.binding.local_variable_get(:amount)
      end
    end
    actual = begin
      trace.enable { caller.run(env::Discount.new, n, other) }
    rescue NoMethodError => e
      raise unless e.name == :bit_length && e.receiver.nil?
      :nil_result
    end
    value = saved ? n : other
    expected = if n.negative? || value.zero?
                 0
               elsif value.negative?
                 :nil_result
               else
                 (value + 1).bit_length
               end
    abort [passed, n, other, actual].inspect unless passed == (n.negative? ? [] : [value]) && actual == expected
  end
  static(source, client_sig: COPIES_SIG, methods: BASE, sig: BASE_SIG)
end
# Receiver in the middle. The guard checks the second Integer.
reordered = GuardedPrice.check(REBOUND.sub("(discount, n, other)", "(other, discount, n)"),
                               COPIES_SIG.sub("::Discount, Integer", "Integer, ::Discount"), BASE, BASE_SIG)
abort reordered.inspect unless reordered.dig(:site, :amount, :position).zero? && reordered[:witness] == stale
bad = ["saved = discount", "discount = other", "saved = saved", "saved = 0", "saved = n + 1",
       "saved = n if other < 0", "saved = n; touch"].map { SAVED.sub("saved = n", _1) }
bad << SAVED.sub("n < 0", "saved < 0")
bad.each do |candidate|
  abort "unchanged copy mutation" if candidate == SAVED
  begin
    GuardedPrice.check(candidate, COPIES_SIG, BASE, BASE_SIG)
    abort "accepted invalid copy #{candidate}"
  rescue ArgumentError
    next
  end
end
puts "Guarded copies: 50 CRuby argument traces, #{bad.size} rejections, both checkers warned on both reads."
