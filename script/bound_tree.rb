# frozen_string_literal: true

require "rbs"
require "json"
require "pathname"
require "tmpdir"

# Independent occurrence oracle for this closed corpus. Symbols mark
# names to check. Strings stand for punctuation or other literal text.
module BoundTree
  module_function

  GONE = :"Lib::Gone"
  CASES = {
    direct: [GONE],
    optional: [GONE, "?"],
    union: ["(", :String, " | ", GONE, ")"],
    array: [:Array, "[", GONE, "]"],
    application: [:Hash, "[", GONE, ", ", :Array, "[", GONE, "?]]"],
    tuple: ["[", GONE, ", ", GONE, "?]"],
    record: ["{ one: ", GONE, ", two: ^(", GONE, ") -> ", GONE, " }"],
    proc: ["^(", GONE, ", ", :String, ") [self: ", GONE, "] -> ", GONE]
  }.freeze
  CORE = Pathname(Gem.loaded_specs.fetch("rbs").full_gem_path) + "core"

  def marked(parts, base = 0)
    text = +""
    sites = []
    parts.each do |part|
      first = base + text.length
      text << part.to_s
      sites << [part.to_s, first, base + text.length] if part.is_a?(Symbol)
    end
    [text, sites]
  end

  # Use the name span, not the extent of an application such as Array[U].
  def tree(type, source)
    case type
    when RBS::Types::ClassInstance, RBS::Types::Interface, RBS::Types::Alias
      loc = type.location[:name]
      site = [type.name.to_s, loc.start_pos, loc.end_pos]
      raise "wrong name slice" unless source[loc.start_pos...loc.end_pos] == site.first.delete_prefix("::")
    end
    { kind: type.class.name.delete_prefix("RBS::Types::"), site:,
      children: type.each_type.map { tree(_1, source) } }
  end

  def walk(node)
    [node[:site]].compact + node[:children].flat_map { walk(_1) }
  end

  # Resolve a sibling fixture with and without the declaration. The
  # appended module leaves every preceding name span untouched.
  def resolution(text, keep:)
    child = keep ? "  class Gone\n  end\n" : ""
    Dir.mktmpdir do |dir|
      path = Pathname(dir) + "probe.rbs"
      path.write(text + "module Lib\n#{child}end\n")
      loader = RBS::EnvironmentLoader.new
      loader.add(path:)
      env = RBS::Environment.from_loader(loader).resolve_type_names
      raise "wrong inventory" unless env.class_decls.key?(RBS::TypeName.parse("::Lib::Gone")) == keep
      decl = env.each_rbs_source.flat_map(&:declarations).grep(RBS::AST::Declarations::Class)
        .find { _1.name.to_s == "::Kept" }
      type = decl.members.first.overloads.first.method_type.type_params.first.upper_bound_type
      walk(tree(type, text))
    end
  end

  def generated
    CASES.to_h do |label, parts|
      prefix = "# 🍀\nclass Kept\n  def value: [X < "
      expression, sites = marked(parts, prefix.length)
      text = prefix + expression + "] () -> X?\nend\n"
      mt = RBS::Parser.parse_signature(text).last.first.members.first.overloads.first.method_type
      param = mt.type_params.fetch(0)
      roots = []
      mt.map_type_bound { |t| roots << t; t }
      raise "bound projection" unless roots.size == 1 && roots.first.equal?(param.upper_bound_type)
      root = tree(roots.first, text)
      [label, { expression:, expected: sites, restricted: param.upper_bound&.to_s, root:,
                before: resolution(text, keep: true), after: resolution(text, keep: false) }]
    end
  end

  def core
    array = (CORE + "array.rbs").read
    decl = RBS::Parser.parse_signature(array).last.find { _1.name.to_s == "Array" }
    methods = decl.members.grep(RBS::AST::Members::MethodDefinition)
    result = {}
    { try_convert: ["[A < ", :Array, "[U], U]"], :[]= => ["[T < ", :_ToAry, "[E]]"] }.each do |key, parts|
      fragment, = marked(parts)
      offsets = array.enum_for(:scan, Regexp.new(Regexp.escape(fragment))).map { Regexp.last_match.begin(0) }
      params = methods.select { _1.name == key }.flat_map(&:overloads).flat_map { _1.method_type.type_params }
      bounds = params.filter_map(&:upper_bound_type)
      raise "changed core bounds" unless offsets.size == bounds.size && bounds.size == (key == :[]= ? 2 : 1)
      bounds.zip(offsets).each_with_index do |(type, offset), i|
        _, sites = marked(parts, offset)
        result[key == :[]= ? :"store#{i}" : key] =
          { expression: type.location.source, expected: sites, root: tree(type, array) }
      end
    end
    ops = (CORE + "rbs/ops.rbs").read
    namespace = RBS::Parser.parse_signature(ops).last.first.members.find { _1.name.to_s == "Ops" }
    iface = namespace.members.find { _1.name.to_s == "_Compare" }
    type = iface.type_params.fetch(1).default_type
    raise "changed core default" unless type.to_s == "(-1 | 0 | 1)?"
    result[:comparison] = { expression: type.location.source, expected: [], root: tree(type, ops) }
    result
  end

  # Delete one complete occurrence or replace it with the first one.
  # The latter preserves both the number of names and their spellings.
  def corrupt(proc_row, duplicate:)
    root = proc_row.fetch(:root)
    children = root.fetch(:children).dup
    children[-1] = children.last.merge(site: duplicate ? children.first.fetch(:site) : nil)
    root.merge(children:)
  end

  def site_term(site)
    name, first, last = site
    raise "unsupported site" unless /\A[A-Za-z_:]+\z/.match?(name) && first.is_a?(Integer) && last.is_a?(Integer)
    "(#{name.to_json}, #{first}, #{last})"
  end

  def forest(nodes)
    nodes.reverse_each.reduce(".done") do |rest, node|
      label = node[:site] ? "(some #{site_term(node[:site])})" : "none"
      "(.node #{label} #{forest(node[:children])} #{rest})"
    end
  end

  def lean(rows)
    lines = ["import Rbs.BoundTree", "open Rbs.BoundTree", "private abbrev Site := String × Nat × Nat"]
    rows.values.each_with_index do |row, i|
      required = row[:expected].map { site_term(_1) }.join(", ")
      actual = walk(row[:root]).map { site_term(_1) }.join(", ")
      lines << "private def tree#{i} : Forest Site := #{forest([row[:root]])}"
      lines << "example : walk tree#{i} = [#{actual}] := by decide +kernel"
      lines << "example : exactSites tree#{i} [#{required}] = true := by decide +kernel"
    end
    row = rows.fetch(:proc)
    required = row[:expected].map { site_term(_1) }.join(", ")
    [false, true].each do |duplicate|
      modified = forest([corrupt(row, duplicate:)])
      lines << "example : exactSites (#{modified} : Forest Site) [#{required}] = false := by decide +kernel"
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = BoundTree.generated.merge(BoundTree.core)
  puts ARGV == ["--lean"] ? BoundTree.lean(data) : JSON.pretty_generate(version: RBS::VERSION, data:)
end
