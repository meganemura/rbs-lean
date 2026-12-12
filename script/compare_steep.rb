# frozen_string_literal: true

# Compare actual argument passing with the read-only, presence-sensitive model.
# A disagreement is an observation, not by itself a bug in Steep.
require "json"
require "open3"
require "tmpdir"
require "yaml"

TYPES = [true, false].product([false, true]).map do |required, nullable|
  { required:, nullable: }
end

def record(type)
  fields = type.fetch(:fields) { { id: type } }
  items = fields.map { |key, t| "#{'?' unless t[:required]}#{key}: #{t.fetch(:type, 'Integer')}#{'?' if t[:nullable]}" }
  "{ #{items.join(', ')} }"
end

def oracle(cases)
  checker = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
  input = cases.map { |c| JSON.generate(c) + "\n" }.join
  output, status = Open3.capture2(checker, stdin_data: input)
  abort "rbs-check failed" unless status.success?
  rows = output.lines.map { |s| JSON.parse(s) }
  abort "Incomplete or reordered results" unless rows.map { |r| r["id"] } == cases.map { |c| c[:id] }
  rows.each do |r|
    abort "Invalid result: #{r.inspect}" unless [true, false].include?(r["ok"]) && !r.key?("error")
  end
  rows
end

def steep(cases)
  Dir.mktmpdir do |dir|
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'matrix.rbs'\n  check 'matrix.rb'\nend\n")
    rb = ["class MatrixTest"]
    sig = rb.dup
    lines = {}
    cases.each do |c|
      name = c.fetch(:id)
      sig << "  def take_#{name}: (#{record(c[:target])}) -> void"
      sig << "  def pass_#{name}: (#{record(c[:source])}) -> void"
      rb << "  def take_#{name}(h); end"
      rb << "  def pass_#{name}(h); take_#{name}(h); end"
      lines[rb.size] = name
    end
    File.write("#{dir}/matrix.rb", (rb << "end").join("\n") + "\n")
    File.write("#{dir}/matrix.rbs", (sig << "end").join("\n") + "\n")

    runner = <<~'CODE'
      gem "prism", "2.1.0"
      gem "rbs", "4.2.0"
      gem "steep", "2.1.0"
      load Gem.bin_path("steep", "steep", "2.1.0")
    CODE
    log, status = Open3.capture2e(Gem.ruby, "-e", runner, "check", "-j1",
                                 "--save-expectations=actual.yml", chdir: dir)
    abort log unless status.success?
    data = YAML.safe_load_file("#{dir}/actual.yml")
    rejected = data.flat_map do |file|
      file.fetch("diagnostics").map do |d|
        unless file["file"] == "matrix.rb" && d["code"] == "Ruby::ArgumentTypeMismatch"
          abort "Unexpected diagnostic: #{d.inspect}"
        end
        lines.fetch(d.dig("range", "start", "line"))
      end
    end
    # A known negative control prevents a skipped file from looking all green.
    abort "Missing nullable-to-Integer control diagnostic" unless rejected.include?("1to0")
    rejected
  end
end

def matrix(types, prefix)
  types.each_index.to_a.repeated_permutation(2).map do |i, j|
    { id: "#{prefix}#{i}to#{j}", source: types.fetch(i), target: types.fetch(j) }
  end
end

pairs = TYPES.product(TYPES).map { |id, age| { fields: { id:, age: } } }
groups = { "one key" => matrix(TYPES, ""), "two keys" => matrix(pairs, "pair") }
extended = TYPES + TYPES.map { _1.merge(type: "String") }
groups["one key involving String"] = matrix(extended, "scalar").select do |c|
  c[:source].key?(:type) || c[:target].key?(:type)
end
cases = groups.values.flatten
results = oracle(cases).to_h { |r| [r.fetch("id"), r] }
rejected = steep(cases)
puts "Steep 2.1.0, RBS 4.2.0, Prism 2.1.0"
groups.each do |label, group|
  differences = group.count do |c|
    result = results.fetch(c[:id])
    accepted = !rejected.include?(c[:id])
    next false if accepted == result["ok"]

    puts "#{record(c[:source])} -> #{record(c[:target])}: Steep=#{accepted}, " \
         "Lean=#{result['ok']}, witness=#{JSON.generate(result['witness'])}"
    true
  end
  puts "#{label}: #{differences} differences in #{group.size} cases."
end
