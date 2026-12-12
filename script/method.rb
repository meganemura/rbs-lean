# frozen_string_literal: true

# Compare the successful unary call relations of two declarations.
# Only RBS text is read. No declared method is invoked.
require_relative "reader"

module MethodContract
  module_function

  def selector(text)
    match = /\A([A-Z]\w*(?:::[A-Z]\w*)*)([.#])([a-z_]\w*[!?=]?)\z/.match(text)
    raise ArgumentError, "expected Owner#method or Owner.method" unless match
    [match[1], match[2] == "#" ? :instance : :singleton, match[3]]
  end

  def owner(text, name)
    raise ArgumentError, "expected UTF-8" unless text.valid_encoding?
    _, directives, decls = RBS::Parser.parse_signature(text)
    raise ArgumentError, "unsupported directives" unless directives.empty?
    kinds = [RBS::AST::Declarations::Class, RBS::AST::Declarations::Module]
    decls.each do |d|
      unless (kinds.include?(d.class) || d.is_a?(RBS::AST::Declarations::Constant)) &&
             !%i[String Integer].include?(d.name.name) &&
             (!d.respond_to?(:members) || d.members.none? { |m| m.is_a?(RBS::AST::Declarations::Base) })
        raise ArgumentError, "expected flat classes, modules or constants without scalar shadows"
      end
    end
    decl = Reader.only(decls.select { |d| d.name.to_s.delete_prefix("::") == name }, name)
    unless kinds.include?(decl.class) && decl.type_params.empty? &&
           (!decl.respond_to?(:self_types) || decl.self_types.empty?) &&
           decl.members.none? { |m| m.is_a?(RBS::AST::Members::Private) || m.is_a?(RBS::AST::Members::Mixin) }
      raise ArgumentError, "expected a non-generic owner without mixins or private sections"
    end
    decl
  end

  def parse(text, selector)
    owner_name, kind, name = selector(selector)
    decl = owner(text, owner_name)
    member = Reader.only(decl.members.select { |m| Reader.defines?(m, name) }, name)
    unless member.is_a?(RBS::AST::Members::MethodDefinition) && member.kind == kind &&
           !member.visibility && !member.overloading? && !member.overloads.empty?
      raise ArgumentError, "expected an ordinary #{kind} method"
    end
    member.overloads.map do |overload|
      f = Reader.positional_function(overload.method_type, name)
      argument = Reader.only(f.required_positionals, "required argument").type
      { argument: Reader.domain(argument), result: Reader.domain(f.return_type) }
    end
  end

  def check(selector, replacement, required, source_policy: "union", target_policy: "union")
    source = parse(replacement, selector)
    target = parse(required, selector)
    policies = { source_policy:, target_policy: }
    row = oracle([{ id: selector, source:, target:, **policies }], "--method").first
    scope = if source_policy == "union" && target_policy == "union"
              { scope: "unary_successful_calls_union_of_matching_results" }
            else
              { scope: "unary_successful_calls_exact_arguments", **policies }
            end
    { status: row.fetch("ok") ? "substitutable" : "incompatible", method: selector, **scope,
      check: row.except("id"),
      sha256: { replacement: Digest::SHA256.hexdigest(replacement), required: Digest::SHA256.hexdigest(required) } }
  end
end

if $PROGRAM_NAME == __FILE__
  mode = ARGV.shift if %w[--first --trust-first].include?(ARGV.first)
  unless ARGV.size == (mode == "--trust-first" ? 2 : 3)
    abort "Usage: ruby script/method.rb [--first] Owner#method REPLACEMENT.rbs REQUIRED.rbs\n" \
          "       ruby script/method.rb --trust-first Owner#method CONTRACT.rbs"
  end
  begin
    selector, *paths = ARGV
    source, target = paths.map { File.binread(_1).force_encoding("UTF-8") }
    result = MethodContract.check(selector, source, target || source,
                                  source_policy: mode == "--first" ? "first" : "union",
                                  target_policy: mode ? "first" : "union")
    puts JSON.generate(result)
    exit(result[:status] == "substitutable" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
