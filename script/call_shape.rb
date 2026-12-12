# frozen_string_literal: true

# One ordinary RBS instance method with one positional parameter and
# one keyword. Compare admitted calls and promised results, not bodies.
require_relative "reader"

module CallShape
  module_function

  def parse(text, selector)
    raise ArgumentError, "expected UTF-8" unless text.valid_encoding?
    owner, method = Reader.selector(selector)
    klass = Reader.lookup(Reader.declarations(text), RBS::AST::Declarations::Class, owner)
    f, pos, key, kw = Reader.positional_and_keyword(klass, method)
    contract = { positional: Reader.domain(pos.type).merge(required: !f.required_positionals.empty?),
                 name: key.to_s,
                 keyword: Reader.domain(kw.type).merge(required: !f.required_keywords.empty?),
                 result: Reader.domain(f.return_type) }
    [contract, f]
  end

  def check(selector, replacement, required, original: selector)
    source, = parse(replacement, selector)
    target, = parse(required, original)
    row = oracle([{ id: selector, source:, target: }], "--call-shape").first
    { status: row.fetch("ok") ? "substitutable" : "incompatible",
      scope: "one_positional_one_keyword", replacement: selector, required: original,
      sha256: { replacement: Digest::SHA256.hexdigest(replacement), required: Digest::SHA256.hexdigest(required) },
      check: row.except("id") }
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/call_shape.rb Owner#method REPLACEMENT.rbs REQUIRED.rbs" unless ARGV.size == 3
  begin
    selector = ARGV.shift
    result = CallShape.check(selector, *ARGV.map { File.binread(_1).force_encoding("UTF-8") })
    puts JSON.generate(result)
    exit(result.fetch(:check).fetch("ok") ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
