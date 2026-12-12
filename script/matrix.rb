# frozen_string_literal: true

# Shared runner for the pinned, generated argument-passing experiments.
require "json"
require "open3"
require "tmpdir"
require "yaml"

def oracle(cases, *args)
  checker = File.expand_path("../.lake/build/bin/rbs-check", __dir__)
  input = cases.map { |c| JSON.generate(c) + "\n" }.join
  output, status = Open3.capture2(checker, *args, stdin_data: input)
  abort "rbs-check failed" unless status.success?
  rows = output.lines.map { |s| JSON.parse(s) }
  abort "Incomplete or reordered results" unless rows.map { |r| r["id"] } == cases.map { |c| c[:id] }
  rows.each do |r|
    abort "Invalid result: #{r.inspect}" unless [true, false].include?(r["ok"]) && !r.key?("error")
  end
  rows
end

def diagnostics(path, lines, control)
  data = YAML.safe_load_file(path)
  rejected = data.flat_map do |file|
    file.fetch("diagnostics").map do |d|
      unless file["file"] == "matrix.rb" && d["code"] == "Ruby::ArgumentTypeMismatch"
        abort "Unexpected diagnostic: #{d.inspect}"
      end
      lines.fetch(d.dig("range", "start", "line"))
    end
  end
  # A known negative control prevents a skipped file from looking all green.
  abort "Missing control diagnostic for #{control} in #{File.basename(path)}" unless rejected.include?(control)
  abort "Duplicate diagnostics in #{path}" unless rejected.uniq == rejected
  rejected
end

def compare_scarp(dir, cases, lines, control, steep)
  gem "scarp", "0.1.0"
  require "scarp"
  log, status = Open3.capture2e(Scarp.command_env, Scarp.executable, "check", "--jobs=1",
                               "--save-expectations=scarp.yml", chdir: dir)
  abort log unless status.success?
  scarp = diagnostics("#{dir}/scarp.yml", lines, control)
  different = cases.select { |c| scarp.include?(c[:id]) != steep.include?(c[:id]) }
  different.each do |c|
    warn "Scarp=#{!scarp.include?(c[:id])}, Steep=#{!steep.include?(c[:id])} for #{c.inspect}"
  end
  abort "#{different.size} Scarp/Steep disagreements in #{cases.size} calls" unless different.empty?
  puts "Scarp #{Scarp::VERSION} and Steep agreed on #{cases.size} calls including the control."
end

def run_steep(cases, render:, control:, probes: {}, scarp: false)
  Dir.mktmpdir do |dir|
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'matrix.rbs'\n  check 'matrix.rb'\nend\n")
    rb = ["class MatrixTest"]
    sig = rb.dup
    lines = {}
    cases.each do |c|
      name = c.fetch(:id)
      sig << "  def take_#{name}: (#{render.call(c[:target])}) -> void"
      sig << "  def pass_#{name}: (#{render.call(c[:source])}) -> void"
      rb << "  def take_#{name}(h); #{probes.fetch(name, '')} end"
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
    rejected = diagnostics("#{dir}/actual.yml", lines, control)
    compare_scarp(dir, cases, lines, control, rejected) if scarp
    if block_given?
      # Execute the very same generated file that Steep just checked.
      shop = Module.new
      shop.module_eval(File.read("#{dir}/matrix.rb"))
      yield shop::MatrixTest.new, rejected
    end
    rejected
  end
end

def matrix(types, prefix)
  types.each_index.to_a.repeated_permutation(2).map do |i, j|
    { id: "#{prefix}#{i}to#{j}", source: types.fetch(i), target: types.fetch(j) }
  end
end
