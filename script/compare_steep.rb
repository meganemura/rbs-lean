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
  "{ #{'?' unless type[:required]}id: Integer#{'?' if type[:nullable]} }"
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

cases = TYPES.each_index.to_a.repeated_permutation(2).map do |i, j|
  { id: "#{i}to#{j}", source: TYPES[i], target: TYPES[j] }
end
results = oracle(cases)
rejected = steep(cases)
differences = cases.zip(results).count do |c, result|
  accepted = !rejected.include?(c[:id])
  next false if accepted == result["ok"]

  puts "#{record(c[:source])} -> #{record(c[:target])}: Steep=#{accepted}, " \
       "Lean=#{result['ok']}, witness=#{JSON.generate(result['witness'])}"
  true
end
puts "#{differences} differences in #{cases.size} cases (Steep 2.1.0, RBS 4.2.0)."
