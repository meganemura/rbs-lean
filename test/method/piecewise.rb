# frozen_string_literal: true

require_relative "diagnostics"
require_relative "../../script/piecewise"

SIG = "class Price\n  def price: (Integer) -> Integer?\nend\n"
ORIGINAL = <<~RUBY_SOURCE
  class Price
    def price(amount)
      return nil if amount < 0
      return 0 if amount == 0
      amount + 1
    end
  end
RUBY_SOURCE
ZERO = ORIGINAL.sub("amount < 0", "amount <= 0")
NEGATIVE = ORIGINAL.sub("return nil", "return 0")
REORDERED = ORIGINAL.sub("return nil if amount < 0\n    return 0 if amount == 0",
                         "return 0 if amount == 0\n    return nil if amount < 0")

PROBE = <<~RUBY_SOURCE
  class Probe
    def run(discount, n)
      return 0 if n < 0
      discount.price(n).bit_length
    end
  end
RUBY_SOURCE

def read_client(code)
  env = Module.new
  env.module_eval(code)
  env::Price.new
end

# The same return type admits all three programs. Pin the concrete
# diagnostics independently of the Lean evidence about each input.
def static(code)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/price.rbs", SIG + "class Probe\n  def run: (Price, Integer) -> Integer\nend\n")
    File.write("#{dir}/probe.rb", PROBE)
    File.write("#{dir}/price.rb", code)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'price.rb', 'probe.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    expected = [["probe.rb", 4, "Ruby::NoMethod"]]
    abort "#{steep} #{scarp}" unless steep == expected && scarp == expected
  end
end

[ORIGINAL, ZERO, NEGATIVE].each { static(_1) }
probe_scope = Module.new
probe_scope.module_eval(PROBE)
caller = probe_scope::Probe.new
abort "unexpected original result" unless caller.run(read_client(ORIGINAL), 0).zero?
abort "negative amount reached price" unless caller.run(read_client(ZERO), -1).zero?
begin
  caller.run(read_client(ZERO), 0)
  abort "missing nil failure at zero"
rescue NoMethodError => e
  raise unless e.name == :bit_length && e.receiver.nil?
end
original = read_client(ORIGINAL)
[
  [ZERO, %w[negative zero], { "amount" => 0, "before" => 0, "after" => nil }],
  [NEGATIVE, [], { "amount" => -1, "before" => nil, "after" => 0 }],
  [REORDERED, %w[negative], nil]
].each do |code, signs, expected|
  report = Piecewise.check("Price#price", ORIGINAL, SIG, code, SIG)
  abort report.inspect unless report.dig(:before, :nil_signs) == ["negative"] &&
                              report.dig(:before, :nonnegative_safe) && report.dig(:after, :nil_signs) == signs &&
                              report.dig(:after, :nonnegative_safe) == !signs.include?("zero") &&
                              report.dig(:check, "witness") == expected &&
                              report.dig(:check, "ok") == expected.nil?
  candidate = read_client(code)
  [-10**49, -2, -1, 0, 1, 2, 10**52].each do |n|
    same = original.price(n) == candidate.price(n)
    expected_same = code == ZERO ? !n.zero? : (code != NEGATIVE || n >= 0)
    abort "unexpected result for #{n}" unless same == expected_same
  end
end

def reject(code, signature)
  Piecewise.parse("Price#price", code, signature)
  abort "unsupported method accepted: #{code}"
rescue ArgumentError
  nil
end
bad = [
  ORIGINAL.sub("< 0", "< 1"), ORIGINAL.sub("< 0", "!= -1"), ORIGINAL.sub("== 0", "== amount"),
  ORIGINAL.sub("amount < 0", "amount.negative?"), ORIGINAL.sub("amount < 0", "other < 0"),
  ORIGINAL.sub("return nil", "nil"), ORIGINAL.sub("return nil", "return side_effect"),
  ORIGINAL.sub("return nil", "return nil, nil"), ORIGINAL.sub("return nil", "return"),
  ORIGINAL.sub("return nil if amount < 0", "if amount < 0 then return nil else return 0 end"),
  ORIGINAL.sub("return nil if amount < 0", "return nil unless amount >= 0"),
  ORIGINAL.sub("amount + 1", "amount * 2"), ORIGINAL.sub("amount + 1", "amount += 1"),
  ORIGINAL.sub("amount + 1", "amount || 0"), ORIGINAL.sub("amount + 1", "touch\n    amount + 1"),
  ORIGINAL.sub("price(amount)", "price(amount = 0)"), ORIGINAL.sub("price(amount)", "price(amount:)"),
  ORIGINAL + ORIGINAL
]
bad.each { reject(_1, SIG) }
bad_signatures = [SIG.sub("Integer?", "Integer"), SIG.sub("(Integer)", "(Integer?)"),
                  SIG.sub("(Integer)", "(?Integer)"), SIG.sub("Integer?", "untyped")]
bad_signatures.each { reject(ORIGINAL, _1) }
puts "Piecewise: two witnessed changes, one equivalent rewrite, 21 CRuby pairs and #{bad.size + bad_signatures.size} rejections."
puts "Steep and Scarp accepted all three methods and flagged bit_length at the three guarded call sites."
