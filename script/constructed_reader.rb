# frozen_string_literal: true

# Combine the real constructor assignments with the declared type slots.
# The changed Ruby text is parsed only. All RBS edits stay in private copies.
require_relative "entry_construction"
require_relative "reader_swap"

module ConstructedReader
  module_function

  def change(text, old, new_text)
    raise ArgumentError, "expected one target" unless text.scan(old).one?
    text.sub(old, new_text)
  end

  def variants
    ruby = SingleEntry::SOURCE.read
    rbs = SingleEntry::SIGNATURE.read
    write = change(ruby, "@name = name", "@name = decl")
    type = change(rbs, "attr_reader name: N", "attr_reader name: D")
    { original: [ruby, rbs], type_only: [ruby, type], assignment_only: [write, rbs],
      both: [write, type], equal_control: [ruby, ReaderSwap.equal_control(type)] }
  end

  def analyze(env, signature, ruby)
    constructor = EntryConstruction.project(ruby)
    root = env.class_decls.fetch(RBS::TypeName.parse(SingleEntry::OWNER)).primary_decl
    types = EntryConstruction.signature(root, constructor)
    inputs = types[:inputs].slice(*SingleEntry::MEMBERS)
    unless SingleEntry::MEMBERS.all? { |k| inputs[k] && constructor[:readers].include?(k) } &&
           types[:inputs][:context] == types[:results][:context]
      raise ArgumentError, "unexpected constructor declaration"
    end
    requests = SingleEntry.requests(env, ruby:, signature:).map do |q|
      id = q.fetch(:id)
      reader = id.split("#").last
      { id:, owner: q.fetch(:owner), parent: q.fetch(:parent), constructor:, reader:, inputs:,
        output: q.fetch(:result), formals: q.fetch(:parameters), arguments: q.fetch(:arguments) }
    end
    unless requests.all? { |q| q[:inputs].values.all? { |v| q[:formals].include?(v) } }
      raise ArgumentError, "expected generic keyword variables"
    end
    rows = oracle(requests, "--constructed-reader")
    builder = RBS::DefinitionBuilder.new(env:)
    rows.each do |row|
      receiver, name = row.fetch("id").split("#")
      d = builder.build_instance(RBS::TypeName.parse(receiver))
      init = EntryConstruction.contract(d, :initialize)
      arguments = EntryConstruction.keywords(init, constructor[:parameters])
      returned = EntryConstruction.contract(d, name.to_sym).type.return_type
      unless row["input_type"] == arguments.fetch(row.fetch("source").to_sym).to_s &&
             row["output_type"] == returned.to_s
        raise "resolved types disagree for #{row['id']}"
      end
    end
    rows
  end

  def each_variant
    Dir.mktmpdir do |tmp|
      dir = Pathname(tmp) + "sig"
      FileUtils.cp_r(SingleEntry::ROOT + "sig", dir)
      signature = dir + "environment.rbs"
      variants.each do |label, (ruby, text)|
        signature.write(text)
        env = SingleEntry.environment(signatures: dir)
        yield label, ruby, env, analyze(env, signature, ruby)
      end
    end
  end
end

if $PROGRAM_NAME == __FILE__
  ConstructedReader.each_variant do |label, _, _, rows|
    puts JSON.generate(variant: label, checked: rows.size, failures: rows.reject { _1["ok"] })
  end
end
