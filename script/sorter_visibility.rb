# frozen_string_literal: true

require_relative "sorter"
require "stringio"

# The original RBS gem runs unchanged. The Ruby implementations are
# generated separately and retain their original method visibilities.
module SorterVisibility
  module_function

  ATTRS = %i[attr_reader attr_writer attr_accessor].freeze
  STYLES = %i[default marker inline override].freeze

  def cases
    rows = ATTRS.product([false, true], STYLES).map do |kind, singleton, style|
      { kind:, singleton:, style:, aliases: true }
    end
    STYLES.each { rows << { kind: :method, singleton: false, style: _1, aliases: true } }
    ATTRS.product([false, true]).each do |kind, reset|
      rows << { kind:, singleton: false, style: :default, aliases: false, private_singleton: true, reset: }
    end
    rows.map.with_index { |row, i| row.merge(name: "Visibility#{i}") }
  end

  def targets(row)
    case row[:kind]
    when :attr_accessor then [:f, :f=]
    when :attr_writer then [:f=]
    else [:f]
    end
  end

  def names(row)
    keys = targets(row)
    row[:aliases] ? keys + keys.map { _1.to_s.tr("f", "g").to_sym } : keys
  end

  def declaration(row)
    me = row[:singleton] ? "self." : ""
    inline = { inline: "private ", override: "public " }.fetch(row[:style], "")
    lines = []
    lines << "private" if %i[marker override].include?(row[:style])
    lines << if row[:kind] == :method
               "#{inline}def f: () -> Integer"
             else
               "#{inline}#{row[:kind]} #{me}f: Integer"
             end
    if row[:aliases]
      targets(row).each { |f| lines << "alias #{me}#{f.to_s.tr("f", "g")} #{me}#{f}" }
    end
    lines << "private def self.other: () -> void" if row[:private_singleton]
    lines << "def extra: () -> void" if row[:reset]
    "class #{row[:name]}\n  #{lines.join("\n  ")}\nend\n"
  end

  def definitions(text, rows)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "fixture.rbs"
      path.write(text)
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      env = RBS::Environment.from_loader(loader).resolve_type_names
      builder = RBS::DefinitionBuilder.new(env:)
      rows.map do |row|
        owner = RBS::TypeName.parse("::#{row[:name]}")
        definition = row[:singleton] ? builder.build_singleton(owner) : builder.build_instance(owner)
        names(row).to_h do |k|
          m = definition.methods.fetch(k)
          target = k.to_s.tr("g", "f").to_sym
          raise "wrong owner" unless m.defined_in == owner
          raise "alias lost" if k != target && m.alias_of != definition.methods.fetch(target)
          [k, [m.accessibility, m.method_types.map(&:to_s)]]
        end
      end
    end
  end

  def locate(members)
    items = members.select { _1.respond_to?(:name) && _1.name == :f }
    Reader.only(items, "definition of f")
  end

  def markers(members)
    target = locate(members)
    members.take_while { !_1.equal?(target) }.filter_map do |m|
      case m
      when RBS::AST::Members::Private then :private
      when RBS::AST::Members::Public then :public
      end
    end
  end

  def sort(input, klass: RBS::Sorter, &check_emission)
    annotated = buckets = nil
    sorter = klass.new(Pathname("."))
    trace = TracePoint.new(:return) do |event|
      next unless event.self.equal?(sorter) && event.method_id == :sort_decl &&
                  event.return_value.is_a?(RBS::AST::Declarations::Class)
      annotated = event.binding.local_variable_get(:visibility_annotated_members)
      buckets = event.binding.local_variable_get(:partitioned)
    end
    result = trace.enable { sorter.sort_decl(input) }
    key, values = Reader.only(buckets.select { |_, xs|
      xs.any? { _1.respond_to?(:name) && _1.name == :f }
    }.to_a, "target bucket")
    stored = locate(values)
    written = locate(result.members)
    observed = {}
    if check_emission
      check_emission.call(stored, written, markers(result.members))
      observed[:written] = written.visibility
    else
      raise "wrong emitted node" unless stored.equal?(written)
    end
    [result, { **observed, markers: markers(input.members), inline: locate(input.members).visibility,
               annotated: locate(annotated).visibility, bucket: key, stored: stored.visibility,
               private_singletons: !buckets[:private_singleton_methods].empty?,
               public_instances: !buckets[:public_instance_methods].empty?, emitted: markers(result.members) }]
  end

  def runtime(row, methods)
    # Compile only our fixed Ruby fixtures. A class-level private marker
    # lies outside the singleton class, while an inline modifier is on
    # the declaration itself. Never derive Ruby access from the RBS result.
    prefix = { inline: "private ", override: "public " }.fetch(row[:style], "")
    lines = []
    lines << "private" if %i[marker override].include?(row[:style])
    lines << "class << self" if row[:singleton]
    lines << (row[:kind] == :method ? "#{prefix}def f; @f; end" : "#{prefix}#{row[:kind]} :f")
    targets(row).each { |f| lines << "alias #{f.to_s.tr("f", "g")} #{f}" } if row[:aliases]
    lines << "end" if row[:singleton]
    lines << "def self.other; end\nprivate_class_method :other" if row[:private_singleton]
    lines << "def extra; end" if row[:reset]
    klass = Class.new
    klass.class_eval(lines.join("\n"), "fixed_visibility_fixture")
    obj = row[:singleton] ? klass : klass.new
    obj.instance_variable_set(:@f, 7)
    methods.each do |k, (visibility, _)|
      raise "original signature mismatch" unless obj.respond_to?(k) == (visibility == :public)
      raise "alias target mismatch" unless obj.method(k).original_name == k.to_s.tr("g", "f").to_sym
      args = k.to_s.end_with?("=") ? [7] : []
      raise "wrong implementation" unless obj.__send__(k, *args) == 7
      begin
        value = obj.public_send(k, *args)
        raise "expected private method" unless visibility == :public && value == 7
      rescue NoMethodError => e
        raise unless e.receiver.equal?(obj) && e.name == k && visibility == :private
      end
    end
  end

  def report(klass: RBS::Sorter, &check_emission)
    rows = cases
    source = rows.map { declaration(_1) }.join
    inputs = RBS::Parser.parse_signature(source).last
    results = inputs.map { sort(_1, klass:, &check_emission) }
    out = StringIO.new
    RBS::Writer.new(out: out).write(results.map(&:first))
    reparsed = RBS::Parser.parse_signature(out.string).last
    before = definitions(source, rows)
    after = definitions(out.string, rows)
    rows.map.with_index do |row, i|
      stage = results[i].last
      emitted = reparsed.fetch(i)
      raise "writer changed visibility" unless markers(emitted.members) == stage[:emitted] &&
                                               locate(emitted.members).visibility == stage.fetch(:written, stage[:stored])
      a, b = before[i], after[i]
      runtime(row, a)
      raise "signature changed" unless a.transform_values(&:last) == b.transform_values(&:last)
      original, final = [a, b].map { |m| Reader.only(m.values.map(&:first).uniq, "shared accessibility") }
      if klass == RBS::Sorter || row[:kind] == :method
        raise "visibility still present" unless stage[:stored].nil?
      end
      row.merge(stage).merge(original:, final:, signatures: a.transform_values(&:last))
    end
  end

  def access(v)
    { public: ".pub", private: ".priv" }.fetch(v)
  end

  def markers_term(xs)
    "[#{xs.map { access(_1) }.join(", ")}]"
  end

  def proof(rows)
    lines = [<<~LEAN]
      import Rbs.SorterVisibility

      -- Generated by script/sorter_visibility.rb --proof on RBS #{RBS::VERSION}.
      namespace VisibilitySamples
      open Rbs.SorterVisibility

      private def replay (attr : Bool) (c : Context) (markers : List Access)
          (inlineValue : Option Access) (original annotated : Access)
          (emitted : List Access) (finalValue : Access) : Bool :=
        decide (contract c.singleton markers inlineValue = original) &&
        decide (effective markers inlineValue = annotated) &&
        decide (emitted = if attr then preceding c else methodMarkers annotated) &&
        decide (contract c.singleton emitted none = finalValue)

    LEAN
    rows.each do |r|
      ctx = [r[:singleton], r[:private_singletons], r[:public_instances]].join(", ")
      inline = r[:inline] ? "(some #{access(r[:inline])})" : "none"
      lines << "-- #{r[:name]} #{r[:kind]} #{r[:style]} via #{r[:bucket]}"
      lines << "example : replay #{r[:kind] != :method} ⟨#{ctx}⟩ #{markers_term(r[:markers])} #{inline}"
      lines << "    #{access(r[:original])} #{access(r[:annotated])} #{markers_term(r[:emitted])} #{access(r[:final])} = true := by decide +kernel"
    end
    lines << "" << "end VisibilitySamples"
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  rows = SorterVisibility.report
  puts ARGV == ["--proof"] ? SorterVisibility.proof(rows) : JSON.pretty_generate(rows)
end
