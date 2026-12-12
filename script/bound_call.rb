# frozen_string_literal: true

require "rbs"
require "scarp"
require "json"
require "yaml"
require "open3"
require "tmpdir"

module BoundCall
  module_function

  SIGNATURE = <<~RBS
    class Pair[A]
      def initialize: [A, B < A] (A, B) -> void
    end
    class Other[A]
      def initialize: [P, B < P] (P, B) -> void
    end
    class Plain
      def self.make: [A, P, B < P] (P, B) -> Pair[A]
      def self.fixed: [A, P, B < String] (P, B) -> Pair[A]
    end
  RBS
  CONFIG = "target :app do\n  signature 'sig'\n  check 'probe.rb'\nend\n"
  METHODS = %w[Pair.new Other.new Plain.make Plain.fixed].freeze
  VALUES = { "Integer" => "1", "String" => '"a"' }.freeze

  def calls
    matrix = METHODS.flat_map do |name|
      VALUES.keys.repeated_permutation(3).map do |args|
        values = args.drop(1).map { VALUES.fetch(_1) }
        [name, args, values, :matrix]
      end
    end
    matrix += [
      ["Pair.new", ["Integer"], ["1", "2"], :short],
      ["Pair.new", %w[String Integer Integer Integer], ["1", "2"], :long],
      ["Pair.new", nil, ["1"], :positional]
    ]
    matrix += METHODS.map { [_1, ["String"] * 3, ['"a"', "1.5"], :float] }
    matrix.map.with_index(1) do |(name, args, values, group), line|
      source = "#{name}(#{values.join(', ')})"
      source += " # $ #{args.join(', ')}" if args
      { line:, name:, args:, source:, group: }
    end
  end

  def position(params)
    bound = params.last.upper_bound_type
    case bound
    when RBS::Types::ClassInstance
      raise "not String" unless bound.name.absolute!.to_s == "::String"
      :fixed
    when RBS::Types::Variable
      index = params.map(&:name).index(bound.name)
      { 0 => :first, 1 => :second }.fetch(index)
    else raise "unknown bound"
    end
  end

  # Read the source before lifting the class parameter into the method.
  # Both initializers bind the upper bound to the first method parameter.
  def contracts(path)
    loader = RBS::EnvironmentLoader.new
    loader.add(path:)
    env = RBS::Environment.from_loader(loader).resolve_type_names
    builder = RBS::DefinitionBuilder.new(env:)
    METHODS.to_h do |name|
      owner, method = name.split(".")
      type = RBS::TypeName.parse("::#{owner}")
      mt = builder.build_singleton(type).methods.fetch(method.to_sym).method_types.fetch(0)
      source = if method == "new"
                 init = builder.build_instance(type).methods.fetch(:initialize).method_types.fetch(0)
                 raise "unexpected initializer" unless init.type_params.size == 2 && position(init.type_params) == :first
                 :second
               else
                 position(mt.type_params)
               end
      params = mt.type_params
      raise "wrong parameters" unless params.size == 3 && mt.type.required_positionals.map { _1.type.name } == params.drop(1).map(&:name)
      [name, { source:, generated: position(params), signature: mt.to_s }]
    end
  end

  def diagnostics(dir, checker, hints)
    cmd = checker == :steep ? [Gem.ruby, Gem.bin_path("steep", "steep"), "check", "-j1"] :
      [Scarp.command_env, Scarp.executable, "check", "--jobs=1"]
    cmd << "--severity-level=hint" if hints
    path = File.join(dir, "#{checker}-#{hints}.yml")
    log, status = Open3.capture2e(*cmd, "--save-expectations=#{path}", chdir: dir)
    raise log unless status.success?
    YAML.safe_load_file(path).flat_map do |file|
      raise "unexpected file" unless file.fetch("file") == "probe.rb"
      file.fetch("diagnostics").map do |d|
        { line: d.fetch("range").fetch("start").fetch("line"),
          code: d.fetch("code"), severity: d.fetch("severity"), message: d.fetch("message") }
      end
    end
  end

  # Observe the pinned Steep service independently of the CLI verdicts.
  # Locate execution points by source statements so drift fails loudly.
  def trace(dir, text, signature: SIGNATURE, project_source: nil)
    require "steep"
    path = Pathname(dir) + "Steepfile"
    project = Steep::Project.new(steepfile_path: path)
    Steep::Project::DSL.parse(project, CONFIG, filename: path.to_s)
    service = Steep::Services::TypeCheckService.new(project:)
    change = Steep::Services::ContentChange.string(signature)
    service.update(changes: { Pathname("sig/probe.rbs") => [change] })
    subtyping = service.signature_services.fetch(:app).current_subtyping or raise "no typing context"
    source = Steep::Source.parse(text, path: Pathname("probe.rb"), factory: subtyping.factory)
    source = project_source.call(source) if project_source
    constant_resolver = RBS::Resolver::ConstantResolver.new(builder: subtyping.factory.definition_builder)
    method = Steep::TypeConstruction.instance_method(:try_method_type)
    file, first = method.source_location
    anchors = { parsed: "if type_args.size == type_arity",
                compared: "if result = no_subtyping?(sub_type: type.value, super_type: upper_bound)",
                instantiated: "type_params = [] #: Array[Interface::TypeParam]" }
    lines = File.readlines(file)
    sites = anchors.to_h do |key, statement|
      index = (first...lines.size).find { lines[_1].strip == statement } or raise "missing #{key}"
      [index + 1, key]
    end
    rows = {}
    tracer = TracePoint.new(:line) do |event|
      stage = sites[event.lineno] or next
      get = event.binding.method(:local_variable_get)
      tapp = get.call(:tapp) or next
      row = rows[tapp.line] ||= {}
      case stage
      when :parsed
        row[:arguments] = get.call(:type_args).map { _1.value.to_s }
        row[:before] = get.call(:method_type).to_s
      when :compared
        row[:compared] = [get.call(:type).value.to_s, get.call(:upper_bound).to_s]
        row[:earlier] = get.call(:args_).map(&:to_s)
      when :instantiated
        row[:substitution] = get.call(:args_)&.map(&:to_s)
        row[:after] = get.call(:method_type).to_s
      end
    end
    typing = tracer.enable(target: method) do
      Steep::Services::TypeCheckService.type_check(source:, subtyping:, constant_resolver:, cursor: nil)
    end
    yield typing if block_given?
    rows
  end

  def judge(upper, args)
    return :tooFew if args.size < 3
    return :tooMany if args.size > 3
    bound = { first: args[0], second: args[1], fixed: "String" }.fetch(upper)
    args.last == bound ? :accepted : :mismatch
  end

  def report
    Dir.mktmpdir do |dir|
      Dir.mkdir("#{dir}/sig")
      path = Pathname(dir) + "sig/probe.rbs"
      path.write(SIGNATURE)
      table = contracts(path)
      requests = calls
      requests.each do |row|
        next unless row[:args]
        spec = table.fetch(row[:name])
        row[:decisions] = [:source, :generated].to_h { |k| [k, judge(spec.fetch(k), row[:args])] }
      end
      text = requests.map { _1[:source] }.join("\n") + "\n"
      File.write("#{dir}/probe.rb", text)
      File.write("#{dir}/Steepfile", CONFIG)
      tools = [:steep, :scarp].to_h do |checker|
        [checker, { default: diagnostics(dir, checker, false), hints: diagnostics(dir, checker, true) }]
      end
      { table:, calls: requests, tools:, trace: trace(dir, text) }
    end
  end

  def lean(report)
    lines = ["import Rbs.BoundCall", "open Rbs.BoundCall"]
    report[:calls].each do |r|
      next unless r[:args]
      args = r[:args].map { |a| { "String" => "⟨false, .string⟩", "Integer" => "⟨false, .integer⟩" }.fetch(a) }
      r[:decisions].each do |kind, verdict|
        bound = report[:table].fetch(r[:name]).fetch(kind)
        term = { first: ".first", second: ".second", fixed: "(.fixed ⟨false, .string⟩)" }.fetch(bound)
        lines << "example : judge #{term} [#{args.join(', ')}] = .#{verdict} := by decide +kernel"
      end
    end
    lines.join("\n") + "\n"
  end
end

if $PROGRAM_NAME == __FILE__
  data = BoundCall.report
  puts ARGV == ["--lean"] ? BoundCall.lean(data) : JSON.pretty_generate(data)
end
