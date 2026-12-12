# frozen_string_literal: true

# Project the two update_columns overloads to a single explicit string
# value, and compare their decoded results with the generated reader.
require_relative "reader"

module EnumWriter
  module_function

  def labels(owner, name)
    Reader.attribute(owner, name)
    enums = owner.fetch("enums")
    unless enums.is_a?(Array) && enums.all? { |e| e.is_a?(Hash) && e["attribute"].is_a?(String) }
      raise ArgumentError, "expected enum declarations"
    end
    values = Reader.only(enums.select { |e| e["attribute"] == name }, "enum #{name}").fetch("values")
    unless values.is_a?(Array) && values.any? && values.all?(String) && values == values.uniq
      raise ArgumentError, "expected unique string labels"
    end
    values
  end

  def keyword_strings(type)
    case type
    when RBS::Types::Union then return type.types.flat_map { keyword_strings(_1) }
    when RBS::Types::Literal
      return [type.literal] if type.literal.is_a?(String)
      return [] if type.literal.is_a?(Symbol)
    end
    raise ArgumentError, "expected only string and symbol literals in enum keyword"
  end

  def writers(decls, model, name)
    klass = Reader.lookup(decls, RBS::AST::Declarations::Class, model)
    if klass.members.any? { |m| Reader.defines?(m, "update_columns") }
      raise ArgumentError, "shadowed update_columns"
    end
    owner = Reader.lookup(decls, RBS::AST::Declarations::Interface, "#{model}::_Record")
    method = Reader.only(owner.members.select { |m| Reader.defines?(m, "update_columns") }, "update_columns")
    unless method.is_a?(RBS::AST::Members::MethodDefinition) && method.kind == :instance &&
           !method.overloading? && !method.visibility && method.overloads.size == 2
      raise ArgumentError, "expected two update_columns overloads"
    end
    functions = method.overloads.map do |overload|
      mt = overload.method_type
      f = mt.type
      unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
             f.optional_positionals.empty? && !f.rest_positionals && f.trailing_positionals.empty? &&
             f.required_keywords.empty? && !f.rest_keywords && f.return_type.is_a?(RBS::Types::Bases::Bool)
        raise ArgumentError, "unexpected update_columns shape"
      end
      f
    end
    keyword = Reader.only(functions.select { |f| f.required_positionals.empty? }, "keyword overload")
    strings = keyword_strings(keyword.optional_keywords.fetch(name.to_sym).type).uniq
    raise ArgumentError, "no string literals in keyword" if strings.empty?
    positional = Reader.only(functions.reject(&:has_keyword?), "positional overload")
    hash = Reader.only(positional.required_positionals, "attributes argument").type
    unless hash.is_a?(RBS::Types::ClassInstance) && hash.name.to_s == "::Hash" && hash.args.size == 2 &&
           hash.args.first.is_a?(RBS::Types::ClassInstance) && hash.args.first.name.to_s == "::String" &&
           hash.args.first.args.empty? && hash.args.last.is_a?(RBS::Types::Bases::Any)
      raise ArgumentError, "expected ::Hash[::String, untyped]"
    end
    { keyword: strings, string_key: "String" }
  end

  def check(selector, facts, generated)
    model, name = Reader.selector(selector)
    raise ArgumentError, "expected UTF-8" unless facts.valid_encoding? && generated.valid_encoding?
    known = labels(Reader.model_row(facts, model), name)
    decls = Reader.declarations(generated)
    type = Reader.generated(decls, model, name)
    reader = Reader.domain(type)
    inputs = writers(decls, model, name)
    requests = inputs.map { |id, writer| { id: id.to_s, labels: known, writer:, reader: } }
    rows = oracle(requests, "--enum")
    checks = inputs.keys.zip(rows).to_h.transform_values { |r| r.except("id") }
    status = rows.all? { _1.fetch("ok") } ? "consistent" : "inconsistent"
    { status:, scope: "successful_identity_string_enum_writes_only", reader: selector, generated: type.to_s,
      labels: known, writers: inputs, checks:,
      sha256: { facts: Digest::SHA256.hexdigest(facts), generated: Digest::SHA256.hexdigest(generated) } }
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/enum_writer.rb Model#reader facts.json generated.rbs" unless ARGV.size == 3
  begin
    selector, *paths = ARGV
    result = EnumWriter.check(selector, *paths.map { File.binread(_1).force_encoding("UTF-8") })
    puts JSON.generate(result)
    exit(result[:status] == "consistent" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
