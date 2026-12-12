# frozen_string_literal: true

# Replay a two-parameter edit on private copies of the installed signatures.
# No Ruby implementation changes. Check only the two inherited reader types.
require "fileutils"
require_relative "single_entry"

module ReaderSwap
  module_function

  def layout(text)
    mod = Reader.only(RBS::Parser.parse_signature(text).last, "RBS module")
    scope = Reader.only(mod.members.grep(RBS::AST::Declarations::Class), "Environment class")
    classes = scope.members.grep(RBS::AST::Declarations::Class)
    base = Reader.only(classes.select { _1.name.to_s == "SingleEntry" }, "SingleEntry")
    pairs = (classes - [base]).to_h do |child|
      raise ArgumentError, "expected SingleEntry" unless child.super_class&.name.to_s == "SingleEntry"
      ["#{SingleEntry::PREFIX}#{child.name}", child.super_class.args]
    end
    pairs[nil] = base.type_params
    unless pairs.size == classes.size && pairs.values.all? { _1.size == 2 }
      raise ArgumentError, "expected two slots and distinct children"
    end
    pairs.transform_values { |slots| slots.map(&:location) }
  end

  def replace(text, edits)
    edited = text.dup
    limit = text.length
    edits.sort_by { |loc, _| -loc.start_pos }.each do |loc, value|
      range = loc.start_pos...loc.end_pos
      unless loc.end_pos <= limit && text[range] == loc.source
        raise ArgumentError, "overlap or stale source range"
      end
      edited[range] = value
      limit = loc.start_pos
    end
    edited
  end

  # Record the source slot used by each destination, even when both
  # slots contain identical bytes. Never infer this from an output diff.
  def edit(text, omit: nil)
    slots = layout(text)
    raise ArgumentError, "unknown child" unless slots.key?(omit)
    origins = {}
    edits = slots.flat_map do |receiver, pair|
      order = receiver && receiver == omit ? [0, 1] : [1, 0]
      origins[receiver] = order if receiver
      pair.zip(pair.values_at(*order).map(&:source))
    end
    [replace(text, edits), origins]
  end

  def snapshot(dir, text)
    file = dir + "environment.rbs"
    file.write(text)
    env = SingleEntry.environment(signatures: dir)
    queries = SingleEntry.requests(env, signature: file)
    rows = oracle(queries, "--generic-reader")
    builder = RBS::DefinitionBuilder.new(env:)
    queries.zip(rows).to_h do |request, row|
      receiver, name = request[:id].split("#")
      method = builder.build_instance(RBS::TypeName.parse(receiver)).methods.fetch(name.to_sym)
      type = Reader.only(method.method_types, "reader signature").type.return_type.to_s
      unless row.fetch("ok") && row.fetch("owner") == method.defined_in.to_s && type == row.fetch("type")
        raise "unexpected lookup for #{request[:id]}"
      end
      [request.fetch(:id), request.merge(type:)]
    end
  end

  def project(before, after, receivers)
    expected = receivers.product(%w[name decl]).map { _1.join("#") }.sort
    raise "reader inventory changed" unless before.keys.sort == expected && after.keys.sort == expected
    changes = {}
    queries = receivers.map do |receiver|
      names = %w[name decl].map { "#{receiver}##{_1}" }
      originals, edited = [before, after].map { _1.values_at(*names) }
      [originals, edited].each do |pair|
        unless pair.first.values_at(:owner, :parent) == [SingleEntry::OWNER] * 2 &&
               pair.map { _1.values_at(:parameters, :arguments, :parent, :owner) }.uniq.one? &&
               pair.map { _1[:result] } == %w[N D]
          raise "expected both readers from SingleEntry"
        end
      end
      a, b = originals.first, edited.first
      raise "expected original layout" unless a[:parameters] == %w[N D]
      changes[receiver] = originals.zip(edited).filter_map do |old, new|
        next if old[:type] == new[:type]
        { reader: old[:id], before: old[:type], after: new[:type] }
      end
      { id: receiver, owner: a[:owner], parameters: a[:parameters], reordered: b[:parameters],
        before: a[:arguments], after: b[:arguments] }
    end
    [queries, changes]
  end

  def compare(before, after, origins)
    queries, changes = project(before, after, origins.keys)
    queries.each { _1[:origins] = origins.fetch(_1[:id]) }
    rows = oracle(queries, "--reader-swap")
    rows.each do |row|
      diff = changes.fetch(row.fetch("id"))
      raise "lookup and reorder checks disagree" unless row.fetch("ok") == diff.empty?
    end
    { origins:, changed: changes.values.flatten, not_universal: rows.reject { _1.fetch("universal") }.map { _1.fetch("id") } }
  end

  def equal_control(original)
    a, b = layout(original).fetch("#{SingleEntry::PREFIX}GlobalEntry")
    replace(original, [[b, a.source]])
  end

  def run(output: nil)
    original = SingleEntry::SIGNATURE.read
    hash = Digest::SHA256.hexdigest(original)
    global = "#{SingleEntry::PREFIX}GlobalEntry"
    equal = equal_control(original)
    Dir.mkdir(output) if output
    files = {}
    summaries = {}
    Dir.mktmpdir do |tmp|
      dir = Pathname(tmp) + "sig"
      FileUtils.cp_r(SingleEntry::ROOT + "sig", dir)
      record = lambda do |label, source|
        files[label] = Digest::SHA256.hexdigest(source)
        (Pathname(output) + "#{label}.rbs").write(source) if output
        snapshot(dir, source)
      end
      { original: original, equal_control: equal }.each do |label, text|
        before = record.call(label, text)
        omissions = label == :original ? [nil, *layout(text).keys.compact] : [nil, global]
        omissions.each do |omit|
          edited, origins = edit(text, omit:)
          name = omit ? "missed_#{omit.split('::').last}" : "coordinated"
          key = "#{label}_#{name}"
          (Pathname(output) + "#{key}.json").write(JSON.pretty_generate(origins) + "\n") if output
          after = record.call(key, edited)
          summaries[key] = compare(before, after, origins)
        end
      end
    end
    raise "installed signature changed" unless hash == Digest::SHA256.file(SingleEntry::SIGNATURE).hexdigest
    { version: RBS::VERSION, sha256: files, comparisons: summaries }
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/reader_swap.rb [NEW_DIRECTORY]" unless ARGV.size <= 1
  puts JSON.pretty_generate(ReaderSwap.run(output: ARGV.first))
end
