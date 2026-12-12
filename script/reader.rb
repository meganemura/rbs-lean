# frozen_string_literal: true

# Check a persisted attribute's saved read domain against two RBS
# declarations. This adapter never boots Rails or executes project code.
require "digest"
require_relative "records"

module Reader
  class UniqueKeys < Hash
    def []=(key, value)
      raise ArgumentError, "duplicate JSON key #{key}" if key?(key)
      super
    end
  end

  module_function

  def only(list, label)
    raise ArgumentError, "expected one #{label}" unless list.is_a?(Array) && list.size == 1
    list.fetch(0)
  end

  def selector(name)
    raise ArgumentError, "expected Model#method" unless /\A[A-Z]\w*(?:::[A-Z]\w*)*#[a-z_]\w*\z/.match?(name)
    name.split("#")
  end

  # Validate the consumed projection. Other metadata, including writes,
  # is deliberately outside this adapter's contract.
  def named_rows(rows, label)
    raise ArgumentError, "expected an array of #{label}" unless rows.is_a?(Array)
    rows.each_with_object({}) do |row, index|
      unless row.is_a?(Hash) && row["name"].is_a?(String) && !row["name"].empty?
        raise ArgumentError, "expected named #{label}"
      end
      name = row.fetch("name")
      raise ArgumentError, "duplicate #{label} #{name}" if index.key?(name)
      index[name] = row
    end
  end

  def model_row(json, model)
    facts = JSON.parse(json, object_class: UniqueKeys)
    unless facts.is_a?(Hash) && [10, 17].any? { |version| facts["railscan"].eql?(version) }
      raise ArgumentError, "expected railscan facts format 10 or 17"
    end
    models = named_rows(facts.fetch("models"), "model")
    models.fetch(model)
  end

  def attribute(owner, name)
    attrs = named_rows(owner.fetch("attributes"), "attribute")
    attrs.each_value do |attr|
      raise ArgumentError, "expected a boolean null flag" unless [true, false].include?(attr.fetch("null"))
      reads = attr.fetch("reads")
      next if reads.nil? # Unrecovered types on other attributes are allowed.
      raise ArgumentError, "expected a read type" unless reads.is_a?(String)
      Scalars.parse(reads)
    end
    if named_rows(owner.fetch("virtual_attributes", []), "virtual attribute").key?(name)
      raise ArgumentError, "ambiguous virtual attribute #{name}"
    end
    attr = attrs.fetch(name)
    raise ArgumentError, "missing read type for #{name}" unless attr.fetch("reads")
    attr
  end

  def declarations(text)
    _, directives, decls = RBS::Parser.parse_signature(text)
    raise ArgumentError, "RBS directives are unsupported" unless directives.empty?
    # Flat, fully named owners only. Avoid interpreting nested declarations,
    # aliases or a local String/Integer as a built-in scalar.
    decls.each do |decl|
      unless (decl.is_a?(RBS::AST::Declarations::Class) || decl.is_a?(RBS::AST::Declarations::Interface)) &&
             decl.members.none? { |m| m.is_a?(RBS::AST::Declarations::Base) } &&
             !%i[String Integer].include?(decl.name.name)
        raise ArgumentError, "unsupported RBS owner or scalar shadow"
      end
    end
    decls
  end

  def lookup(decls, kind, name)
    owner = only(decls.select { |d| d.name.to_s.delete_prefix("::") == name }, name)
    unless owner.is_a?(kind) && owner.type_params.empty? &&
           owner.members.none? { |m| m.is_a?(RBS::AST::Members::Private) || m.is_a?(RBS::AST::Members::Prepend) }
      raise ArgumentError, "unexpected declaration for #{name}"
    end
    owner
  end

  def defines?(member, name)
    case member
    when RBS::AST::Members::Alias
      member.new_name.to_s == name
    when RBS::AST::Members::AttrWriter
      "#{member.name}=" == name
    when RBS::AST::Members::AttrAccessor
      member.name.to_s == name || "#{member.name}=" == name
    else
      member.respond_to?(:name) && member.name.to_s == name
    end
  end

  def method_signature(owner, name)
    if owner.members.any? { |m| m.is_a?(RBS::AST::Members::Include) }
      raise ArgumentError, "unsupported mixin on #{owner.name}"
    end
    member = only(owner.members.select { |m| defines?(m, name) }, "method #{name}")
    unless member.is_a?(RBS::AST::Members::MethodDefinition) && member.kind == :instance &&
           !member.overloading? && !member.visibility && member.overloads.one?
      raise ArgumentError, "expected one ordinary instance method #{name}"
    end
    member.overloads.first.method_type
  end

  def method_type(owner, name)
    positional_function(method_signature(owner, name), name)
  end

  def positional_and_keyword(klass, method)
    mt = method_signature(klass, method)
    f = mt.type
    unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
           !f.rest_positionals && !f.rest_keywords && f.trailing_positionals.empty?
      raise ArgumentError, "expected a non-generic signature without rest, forwarding or block"
    end
    pos = only(f.required_positionals + f.optional_positionals, "RBS positional")
    key, kw = only(f.required_keywords.to_a + f.optional_keywords.to_a, "RBS keyword")
    [f, pos, key, kw]
  end

  def positional_function(mt, name)
    f = mt.type
    unless mt.type_params.empty? && !mt.block && f.is_a?(RBS::Types::Function) && !f.forwarding? &&
           !f.has_keyword? && f.optional_positionals.empty? && !f.rest_positionals && f.trailing_positionals.empty?
      raise ArgumentError, "expected a fixed positional signature for #{name}"
    end
    f
  end

  def generated(decls, model, name)
    klass = lookup(decls, RBS::AST::Declarations::Class, model)
    iface = "#{model}::_Record"
    includes = klass.members.grep(RBS::AST::Members::Include)
    # Railscan emits external concerns first, then the record interface.
    record = includes.pop
    unless record && record.name.to_s == "::#{iface}" && record.args.empty? &&
           includes.all? { |m| m.name.absolute? && m.name.class? && m.args.empty? }
      raise ArgumentError, "expected final include ::#{iface}"
    end
    if klass.members.any? { |m| defines?(m, name) }
      raise ArgumentError, "direct declaration may shadow #{name}"
    end
    reader = method_type(lookup(decls, RBS::AST::Declarations::Interface, iface), name)
    raise ArgumentError, "expected a zero-argument reader" unless reader.required_positionals.empty?
    reader.return_type
  end

  def parameter(decls, owner, name)
    klass = lookup(decls, RBS::AST::Declarations::Class, owner)
    only(method_type(klass, name).required_positionals, "required argument").type
  end

  def domain(type, nullable = false)
    values = Records.alternatives(type)
    raise ArgumentError, "nil-only domains are unsupported" if values.compact.empty?
    { required: true, nullable: nullable || values.include?(nil), type: values.compact }
  end

  def inclusions(checks)
    requests = checks.map { |label, (a, b)| { id: label.to_s, source: a, target: b } }
    checks.keys.zip(oracle(requests)).to_h.transform_values do |row|
      result = { included: row.fetch("ok") }
      result[:counterexample] = row.fetch("witness").fetch("id") unless result[:included]
      result
    end
  end

  # Use one extraction for the static comparison and any observation batch.
  def prepare(reader, target, files)
    model, name = selector(reader)
    owner, method = selector(target)
    raise ArgumentError, "expected UTF-8" unless files.values.all?(&:valid_encoding?)
    attr = attribute(model_row(files.fetch(:facts), model), name)
    readers = declarations(files.fetch(:generated))
    consumers = declarations(files.fetch(:consumer))
    names = (readers + consumers).map { |d| d.name.to_s.delete_prefix("::") }
    raise ArgumentError, "duplicate RBS owner" unless names.uniq.size == names.size
    type = generated(readers, model, name)
    param = parameter(consumers, owner, method)
    domains = { facts: domain(Scalars.parse(attr.fetch("reads")), attr.fetch("null")),
                generated: domain(type), parameter: domain(param) }
    checks = inclusions(facts_to_reader: domains.values_at(:facts, :generated),
                        reader_to_facts: domains.values_at(:generated, :facts),
                        reader_to_parameter: domains.values_at(:generated, :parameter))
    status = if !checks[:facts_to_reader][:included] || !checks[:reader_to_facts][:included]
               "reader_mismatch"
             elsif !checks[:reader_to_parameter][:included]
               "incompatible"
             else
               "compatible"
             end
    report = { status:, scope: "saved_read_domains_only", reader:, reads: attr.fetch("reads"), nullable: attr.fetch("null"),
               generated: type.to_s, target:, parameter: param.to_s, checks:,
               sha256: files.transform_values { |bytes| Digest::SHA256.hexdigest(bytes) } }
    [report, domains]
  end

  def check(reader, target, files)
    prepare(reader, target, files).first
  end

  def read_files(paths)
    %i[facts generated consumer].zip(paths).to_h.transform_values { |path| File.binread(path).force_encoding("UTF-8") }
  end
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/reader.rb Model#reader Class#method facts.json generated.rbs consumer.rbs" unless ARGV.size == 5
  reader, target, *paths = ARGV
  begin
    files = Reader.read_files(paths)
    result = Reader.check(reader, target, files)
    puts JSON.generate(result)
    exit(result[:status] == "compatible" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
