# frozen_string_literal: true

# Measure the diagnostics as displayed by each checker at both thresholds.
# The source and assertion are kept intact in sorter.rb. The separate
# probe repeats the exact same hash against the same RBS record alias.
require_relative "sorter_buckets"
require "scarp"

module SorterDiagnostics
  module_function

  CONFIG = <<~STEEP
    target :sorter do
      library "rbs", "prism"
      signature "probe.rbs"
      check "sorter.rb"
      check "probe.rb"
    end
  STEEP
  SIG = <<~RBS
    class PartitionProbe
      def probe: () -> void
      def accept: (RBS::Sorter::partitioned) -> void
      def result: () -> RBS::Sorter::partitioned
    end
  RBS
  FIXTURE = File.expand_path("../test/method/sorter_diagnostics.tsv", __dir__)

  def inputs(source)
    hash = SorterUpdates.body(source).last.statements.body.first.value.slice
    probe = <<~RUBY
      class PartitionProbe
        def probe
          "🍀"; asserted = #{hash} #: RBS::Sorter::partitioned
          # @type var annotated: RBS::Sorter::partitioned
          "🍀"; annotated = #{hash}
          accept(asserted)
          accept(annotated)
          "🍀"; accept(#{hash})
          "🍀"; accept(123)
        end

        def accept(value); end

        def result
          #{hash}
        end
      end
    RUBY
    [{ "sorter.rb" => source, "probe.rb" => probe }, hash]
  end

  def run(dir, checker, hints)
    cmd = case checker
          when "Steep" then [Gem.ruby, Gem.bin_path("steep", "steep"), "check", "-j1"]
          when "Scarp" then [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]
          end
    path = "#{checker}-#{hints}.yml"
    cmd << "--severity-level=hint" if hints
    log, status = Open3.capture2e(*cmd, "--save-expectations=#{path}", chdir: dir)
    raise log unless status.success?
    YAML.safe_load_file(File.join(dir, path)).flat_map do |file|
      file.fetch("diagnostics").map { |d| [file.fetch("file"), d.fetch("code"), d.fetch("severity"), d.fetch("range")] }
    end
  end

  # Saved expectations use one-based lines and zero-based character
  # columns. Verify both endpoints against the exact expected text.
  def point(text, pos)
    line, column = pos.values_at("line", "character")
    lines = text.lines
    head = lines.fetch(line - 1).slice(0, column)
    raise "invalid column" unless line.positive? && head.size == column
    prefix = lines.take(line - 1).join + head
    ["#{line}:#{column}", head.bytesize, head.encode("UTF-16LE").bytesize / 2, prefix.size, prefix.bytesize]
  end

  def report
    rows = []
    { "original" => SorterBuckets::SOURCE, "fixed" => SorterBuckets.fixed }.each do |label, source|
      files, hash = inputs(source)
      Dir.mktmpdir do |dir|
        files.merge("Steepfile" => CONFIG, "probe.rbs" => SIG).each { |f, text| File.write(File.join(dir, f), text) }
        %w[Steep Scarp].each do |checker|
          [false, true].each do |hints|
            mode = hints ? "hint" : "default"
            controls = 0
            run(dir, checker, hints).each do |file, code, severity, range|
              text = files.fetch(file)
              start, stop = %w[start end].map { point(text, range.fetch(_1)) }
              subject = text.byteslice(start.last...stop.last)
              role = if file == "sorter.rb" && subject == "#{hash} #: partitioned"
                       "sorter"
                     elsif subject == "#{hash} #: RBS::Sorter::partitioned"
                       "assertion"
                     elsif subject == "annotated = #{hash}"
                       "local"
                     elsif subject == hash
                       "argument"
                     elsif subject == "result"
                       "return"
                     elsif file == "probe.rb" && subject == "123"
                       raise "wrong control diagnostic" unless code == "Ruby::ArgumentTypeMismatch" && severity == "ERROR"
                       controls += 1
                       "control"
                     else
                       raise "unexpected diagnostic #{checker} #{file} #{code} #{range} #{subject[0...64]}"
                     end
              unless subject == text[start[-2]...stop[-2]]
                raise "byte and character ranges disagree"
              end
              rows << [label, checker, mode, file, role, code, severity, *start, *stop]
            end
            raise "missing or duplicate control for #{checker} #{mode} #{label}" unless controls == 1
          end
        end
      end
    end
    rows.sort
  end

  def render
    header = %w[case checker threshold file site code severity]
    header += %w[start end].product(%w[line:column byte_column utf16_column character_offset byte_offset]).map { _1.join("_") }
    ([header] + report).map { _1.join("\t") + "\n" }.join
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV == ["--probe"]
    print SorterDiagnostics.inputs(SorterBuckets::SOURCE).first.fetch("probe.rb")
    exit
  end
  output = SorterDiagnostics.render
  if ARGV == ["--check"]
    abort "unexpected sorter diagnostics\n#{output}" unless output == File.read(SorterDiagnostics::FIXTURE)
    puts "Sorter: checked default and hint diagnostics, record boundaries, and Unicode positions in Steep and Scarp."
  else
    print output
  end
end
