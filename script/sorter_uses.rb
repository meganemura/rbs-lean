# frozen_string_literal: true

require_relative "sorter"
require "fileutils"
require "stringio"

# Compare the installed #run and one isolated change to parser-to-writer
# forwarding. Neither the classifier nor sort_decl itself is changed.
module SorterUses
  module_function

  SOURCE = SorterUpdates::SOURCE
  EDITS = {
    "_, _, sigs = Parser.parse_signature(buffer)" => "_, directives, sigs = Parser.parse_signature(buffer)",
    "writer.write _ = sigs" => "writer.write _ = directives + sigs"
  }.freeze
  REFERENCES = {
    "ast/ruby/comment_block.rbs" => ["::RBS::AST::Ruby::CommentBlock", :initialize],
    "inline_parser/comment_association.rbs" => ["::RBS::InlineParser::CommentAssociation", :blocks],
    "inline_parser.rbs" => ["::RBS::InlineParser::Parser", :parse_super_class]
  }.freeze

  def fixed
    EDITS.reduce(SOURCE) do |text, (old, replacement)|
      raise "ambiguous change" unless text.scan(old).one?
      text.sub(old, replacement)
    end
  end

  def candidate(text)
    raise ArgumentError, "out-of-scope edit" unless text == fixed
    parsed = Prism.parse(text)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    methods = parsed.value.statements.body.first.body.body.first.body.body.grep(Prism::DefNode)
    method = Reader.only(methods.select { _1.name == :run }, "run method")
    Class.new(RBS::Sorter).tap do |klass|
      # Reproduce the unqualified constants used by the method in RBS.
      klass.const_set(:Buffer, RBS::Buffer)
      klass.const_set(:Parser, RBS::Parser)
      klass.class_eval(method.slice, "isolated_use_forwarding", method.location.start_line)
    end
  end

  def imports(directives)
    bindings = directives.flat_map do |d|
      raise ArgumentError, "expected use directives" unless d.is_a?(RBS::AST::Directives::Use)
      d.clauses.map do |clause|
        unless clause.is_a?(RBS::AST::Directives::Use::SingleClause)
          raise ArgumentError, "expected an explicit use clause"
        end
        [(clause.new_name || clause.type_name.name).to_s, clause.type_name.to_s]
      end
    end
    raise ArgumentError, "duplicate local name" unless bindings.map(&:first).uniq.size == bindings.size
    bindings
  end

  # #run opens its path for writing. Only use fresh temporary files.
  def run(text, klass)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "input.rbs"
      path.write(text)
      parsed = []
      received = []
      trace = TracePoint.new(:call, :return) do |ev|
        if ev.event == :return && ev.self.equal?(RBS::Parser) && ev.method_id == :parse_signature
          parsed << ev.return_value.fetch(1)
        elsif ev.event == :call && ev.self.is_a?(RBS::Writer) && ev.method_id == :write
          received << ev.binding.local_variable_get(:contents).grep(RBS::AST::Directives::Use)
        end
      end
      trace.enable { klass.new(path, stdout: StringIO.new).run }
      directives = Reader.only(parsed, "parse result")
      forwarded = Reader.only(received, "writer input")
      expected = klass == RBS::Sorter ? [] : directives
      raise "wrong writer objects" unless forwarded.size == expected.size &&
        forwarded.zip(expected).all? { |actual, item| actual.equal?(item) }
      output = path.read
      emitted = imports(RBS::Parser.parse_signature(output).fetch(1))
      raise "changed use" unless emitted == imports(forwarded)
      [output, imports(directives)]
    end
  end

  def definitions(path, bundle: false)
    loader = RBS::EnvironmentLoader.new
    if bundle
      %w[json prism pathname rdoc optparse tsort logger monitor ripper strscan pp].each { loader.add(library: _1) }
    end
    loader.add(path:)
    RBS::DefinitionBuilder.new(env: RBS::Environment.from_loader(loader).resolve_type_names)
  end

  def method_type(builder, owner, key)
    definition = builder.build_instance(RBS::TypeName.parse(owner))
    mt = Reader.only(definition.methods.fetch(key).method_types, key.to_s)
    { type: mt.to_s }
  rescue RBS::NoTypeFoundError => e
    { missing: e.type_name.to_s }
  end

  def resolve(text)
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "input.rbs"
      path.write(text)
      method_type(definitions(path), "::Probe", :read)
    end
  end

  def examples(edited)
    decl = "module Lib\n  class Thing\n  end\nend\n"
    global = "class Thing\nend\n"
    explicit = "use Lib::Thing\n"
    read = "class Probe\n  def read: () -> Thing\nend\n"
    { missing: explicit + decl, shadow: explicit + decl + global,
      renamed: "use Lib::Thing as Item\n" + decl + "class Item\nend\n",
      same: "use Thing\n" + global, unbound: global }.to_h do |key, prefix|
      text = prefix + (key == :renamed ? read.sub("Thing", "Item") : read)
      a, imports = run(text, RBS::Sorter)
      b, = run(text, edited)
      [key, { imports:, input: resolve(text), original: resolve(a), fixed: resolve(b) }]
    end
  end

  def corpus(edited)
    root = SingleEntry::ROOT + "sig"
    files = root.glob("**/*.rbs").sort
    failed = []
    changed = {}
    Dir.mktmpdir do |dir|
      paths = { input: root, original: Pathname(dir) + "original", fixed: Pathname(dir) + "fixed" }
      FileUtils.cp_r(root, paths[:original])
      FileUtils.cp_r(root, paths[:fixed])
      files.each do |file|
        name = file.relative_path_from(root).to_s
        outputs = [RBS::Sorter, edited].map do |klass|
          run(file.read, klass)
        rescue NoMethodError => e
          raise unless e.name == :<< && e.receiver.nil?
          nil
        end
        if outputs.all?(&:nil?)
          failed << name
          next
        end
        raise "asymmetric failure" if outputs.any?(&:nil?)
        (a, bindings), (b, _) = outputs
        raise "unrelated byte change" if bindings.empty? && a != b
        changed[name] = bindings if a != b
        (paths[:original] + name).write(a)
        (paths[:fixed] + name).write(b)
      end
      # Raw outputs only, including their actual directives. Files with
      # the separate class-alias issue retain their original signatures.
      methods = paths.transform_values do |path|
        builder = definitions(path, bundle: true)
        REFERENCES.transform_values { |owner, key| method_type(builder, owner, key) }
      end
      { files: files.size, failed:, changed:, methods: }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  if ARGV == ["--source"]
    print SorterUses.fixed
  else
    edited = SorterUses.candidate(SorterUses.fixed)
    puts JSON.pretty_generate(examples: SorterUses.examples(edited), corpus: SorterUses.corpus(edited))
  end
end
