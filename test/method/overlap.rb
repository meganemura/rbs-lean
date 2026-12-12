# frozen_string_literal: true

require "scarp"
require_relative "../../script/static_call"

def signature(clauses, return_type)
  <<~RBS
    class Choice
      def pick: #{clauses.join(" | ")}
    end

    class Client
      def consume: (Choice) -> #{return_type}
    end

    class Probe
      def need_int: (Integer) -> void
      def need_str: (String) -> void
      def run: (Choice, Integer) -> void
    end
  RBS
end

def typecheck(name, dir, *args)
  path = "#{dir}/#{name}.yml"
  output, status = Open3.capture2e(*args, "--save-expectations=#{path}", chdir: dir)
  abort output unless status.success?
  YAML.safe_load_file(path).flat_map do |file|
    file.fetch("diagnostics").map do |diagnostic|
      [file.fetch("file"), diagnostic.dig("range", "start", "line"), diagnostic.fetch("code")]
    end
  end
end

# Predict the exact diagnostics independently for a supplied expression
# type. Check ordinal selection separately from result compatibility.
def predictions(sig)
  method = MethodContract.parse(sig, "Choice#pick")
  probes = ["1", "2", "Integer"].product(["Integer", "String"])
  requests = probes.map.with_index do |(a, p), index|
    { id: "p#{index}", method:, argument: Reader.domain(Scalars.parse(a)), consumer: Reader.domain(Scalars.parse(p)) }
  end
  oracle(requests, "--static-call").each_with_index.filter_map do |row, i|
    next if row.fetch("ok")
    code = row.fetch("selected").nil? ? "Ruby::UnresolvedOverloading" : "Ruby::ArgumentTypeMismatch"
    ["probe.rb", i + 5, code]
  end
end

def probe_source
  <<~RUBY_SOURCE
    class Probe
      def need_int(x); end
      def need_str(x); end
      def run(c, n)
        need_int(c.pick(1))
        need_str(c.pick(1))
        need_int(c.pick(2))
        need_str(c.pick(2))
        need_int(c.pick(n))
        need_str(c.pick(n))
      end
    end
  RUBY_SOURCE
end

def check_pairs(sig, reversed)
  contract = MethodContract.parse(sig, "Choice#pick")
  reordered = MethodContract.parse(reversed, "Choice#pick")
  [contract, reordered].permutation.each do |source, target|
    row = oracle([{ id: "reorder", source:, target: }], "--method").first
    abort "permutation changed the relation" unless row.fetch("ok")
  end

  # All four declarations already cover 1 and 2. By Method.pair_iff,
  # adding one exact pair is valid iff that pair was already permitted.
  pairs = [1, 2].product(["example", 7])
  requests = pairs.map.with_index do |(argument, result), index|
    clause = { argument:, result: }.transform_values { Reader.domain(Scalars.parse(JSON.generate(_1))) }
    { id: "pair-#{index}", source: [clause, *contract], target: contract }
  end
  oracle(requests, "--method").zip(pairs).map do |row, (x, y)|
    unless row.fetch("ok")
      abort row.inspect unless row.fetch("witness") == { "argument" => x, "result" => y }
    end
    row.fetch("ok")
  end
end

narrow = "(1) -> String"
broad = "(Integer) -> Integer"
disjoint = "(2) -> Integer"
cases = {
  literal_first: [narrow, broad], integer_first: [broad, narrow],
  disjoint: [narrow, disjoint], reversed: [disjoint, narrow]
}

def policy_check(dir, mode, expected)
  paths = ["#{dir}/sig/choice.rbs"]
  paths << "#{dir}/reversed.rbs" if mode == "--first"
  script = File.expand_path("../../script/method.rb", __dir__)
  out, err, status = Open3.capture3(Gem.ruby, script, mode, "Choice#pick", *paths)
  abort "#{out} #{err}" unless status.exitstatus == (expected ? 1 : 0)
  report = JSON.parse(out)
  abort out unless report.fetch("source_policy") == (mode == "--first" ? "first" : "union") &&
                   report.fetch("target_policy") == "first"
  want = expected ? { "ok" => false, "failed" => ["result"], "witness" => expected } : { "ok" => true, "failed" => [] }
  abort out unless report.fetch("check") == want
  report.dig("check", "witness")
end

cases.each do |name, clauses|
  Dir.mktmpdir do |dir|
    integer_first = name == :integer_first
    return_type = integer_first ? "Integer" : "String"
    sig = signature(clauses, return_type)
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/choice.rbs", sig)
    File.write("#{dir}/probe.rb", probe_source)
    File.write("#{dir}/client.rb", <<~CLIENT)
      class Client
        def consume(choice)
          choice.pick(1).#{integer_first ? "bit_length" : "upcase"}
        end
      end
    CLIENT
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'probe.rb', 'client.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    overlapping = clauses.include?(broad)
    # These paired argument checks use the same client for every order.
    # The separate client.rb must have no diagnostics at all.
    mismatch = "Ruby::ArgumentTypeMismatch"
    unresolved = "Ruby::UnresolvedOverloading"
    expected = [["probe.rb", integer_first ? 6 : 5, mismatch], ["probe.rb", 8, mismatch]]
    if overlapping
      expected << ["probe.rb", 10, mismatch]
    else
      expected.concat([["probe.rb", 9, unresolved], ["probe.rb", 10, unresolved]])
    end
    predicted = predictions(sig)
    unless steep == expected && scarp == expected && predicted == expected
      abort "#{name}: #{steep} / #{scarp} / #{predicted}"
    end
    reversed = signature(clauses.reverse, return_type)
    File.write("#{dir}/reversed.rbs", reversed)
    accepted = check_pairs(sig, reversed)
    abort "#{name}: #{accepted}" unless accepted == [true, overlapping, false, true]
    if overlapping
      order_failure = { "argument" => 1, "result" => integer_first ? 0 : "" }
      trust_failure = { "argument" => 1, "result" => integer_first ? "" : 0 }
    end
    policy_check(dir, "--first", order_failure)
    witness = policy_check(dir, "--trust-first", trust_failure)
    out, err, status = Open3.capture3(Gem.ruby, File.join(__dir__, "runtime.rb"), JSON.generate(witness), chdir: dir)
    abort "#{err} #{out}" unless status.success?
    runtime = JSON.parse(out)
    abort "runtime and Lean disagree" unless runtime.fetch("accepted") == accepted
    calls = case name
            when :literal_first then ["EXAMPLE", "missing upcase"]
            when :integer_first then ["missing bit_length", 3]
            else ["EXAMPLE", "rejected"]
            end
    abort "#{name}: #{runtime}" unless runtime.fetch("client") == calls
    if witness
      expected_error = integer_first ? "missing bit_length" : "missing upcase"
      abort runtime.inspect unless runtime.fetch("replay") == expected_error
    end
    puts "#{name}: checked client expects #{return_type}, runtime #{calls.inspect}."
  end
end
