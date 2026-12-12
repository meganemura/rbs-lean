# frozen_string_literal: true

require_relative "../../script/safe_navigation"

builder = RBS::DefinitionBuilder
path = builder.instance_method(:define_method).source_location.first
original = File.read(path)
site = "self_type_methods&.fetch(original.old_name, nil)"
edited = original.sub(site, "self_type_methods&.fetch((begin; guarded_name = original.old_name; guarded_name; end), nil)")
proof = SafeNavigation.render(original, edited)
ArithmeticCertificate.replay(proof)
default_edited = original.sub("        original_method = methods[original.old_name]",
                              "        missing_value = nil\n        original_method = methods[original.old_name]")
                         .sub(site, "self_type_methods&.fetch(original.old_name, missing_value)")
default_proof = SafeNavigation.render(original, default_edited)
ArithmeticCertificate.replay(default_proof)

[
  edited.sub("guarded_name; end", "original.new_name; end"),
  edited.gsub(/\bguarded_name\b/, "methods"),
  edited.sub("end), nil)", "end), original)"),
  original.sub("original_method = methods[original.old_name]", "guarded_name = original.old_name\n        original_method = methods[original.old_name]")
          .sub(site, "self_type_methods&.fetch(guarded_name, nil)"),
  default_edited.sub("missing_value = nil", "missing_value = original.old_name"),
  default_edited.sub("missing_value = nil", "missing_value = false"),
  default_edited.sub("original.old_name, missing_value", "original.new_name, missing_value")
].each do |mutant|
  abort "mutation did not change the guarded lookup" if mutant == edited
  SafeNavigation.render(original, mutant)
  abort "accepted a changed guarded lookup"
rescue ArgumentError
  next
end

variants = [edited, default_edited].map do |source|
  definition = SafeNavigation.definition(source, SafeNavigation.pinned_site(original))
  RBS.module_eval(<<~RUBY, __FILE__, __LINE__)
    ::Class.new(DefinitionBuilder) do
      #{definition.slice}
    end
  RUBY
end

Dir.mktmpdir("rbs-guarded-alias") do |dir|
  left, right, evidence = %w[before.rb after.rb proof.lean].map { File.join(dir, _1) }
  File.write(left, original)
  File.write(right, edited)
  cli = [Gem.ruby, File.expand_path("../../script/safe_navigation.rb", __dir__)]
  issued, status = Open3.capture2e(*cli, "issue", left, right)
  abort issued unless status.success? && issued == proof
  File.write(evidence, issued)
  output, status = Open3.capture2e(*cli, "verify", left, right, evidence)
  abort output unless status.success? && JSON.parse(output).fetch("scope") == "guarded_alias_argument"
  File.write(evidence, proof + "\n")
  output, status = Open3.capture2e(*cli, "verify", left, right, evidence)
  abort output unless status.exitstatus == 1 && JSON.parse(output).fetch("status") == "mismatch"
  File.write(right, default_edited)
  File.write(evidence, default_proof)
  output, status = Open3.capture2e(*cli, "verify", left, right, evidence)
  abort output unless status.success? && JSON.parse(output).fetch("scope") == "guarded_alias_nil_default"

  sig = File.join(dir, "sig")
  Dir.mkdir(sig)
  File.write(File.join(sig, "example.rbs"), <<~RBS)
    interface _Named
      def label: () -> String
    end
    module Aliases : _Named
      alias title label
    end
    class Report
      include Aliases
      def label: () -> String
    end
    class Missing
      alias title absent
    end
  RBS
  loader = RBS::EnvironmentLoader.new
  loader.add(path: Pathname(sig))
  env = RBS::Environment.from_loader(loader).resolve_type_names
  observations = [builder, *variants].map do |klass|
    instance = klass.new(env:)
    resolved = instance.build_instance(RBS::TypeName.parse("::Report"))
    title = resolved.methods.fetch(:title).method_types.map(&:to_s)
    begin
      instance.build_instance(RBS::TypeName.parse("::Missing"))
      abort "expected a missing alias error"
    rescue RBS::UnknownMethodAliasError => error
      [title, error.class, error.message]
    end
  end
  abort observations.inspect unless observations.uniq.one? && observations.first.first == ["() -> ::String"]
end
puts "Verified the guarded alias lookup and literal nil extraction, and rejected seven source mutations and an altered proof."

require "steep"

group = Steep::Server::Master::GroupHandler
group_source = File.read(group.instance_method(:process_response).source_location.first)
callback = "completion_handler&.call(handlers.values)"
callback_edit = "completion_handler&.call((begin; completed_handlers = handlers.values; completed_handlers; end))"
group_updated = group_source.sub(callback, callback_edit)
group_eager = group_source.sub(callback, "completed_handlers = handlers.values\n              completion_handler&.call(completed_handlers)")
group_proof = SafeNavigation.render(group_source, group_updated)
ArithmeticCertificate.replay(group_proof)
begin
  SafeNavigation.render(group_source, group_eager)
  abort "accepted an eager completion argument"
rescue ArgumentError
  # The observed argument would escape the safe-navigation guard.
end

info = SafeNavigation.pinned_site(group_source)
variants = [group_updated, group_eager].map do |ruby|
  definition = SafeNavigation.definition(ruby, info)
  Class.new(group) { class_eval(definition.slice, __FILE__) }
end
count = [group, *variants].map do |klass|
  [false, true].map do |has_callback|
    instance = klass.new
    handler = Steep::Server::Master::ResultHandler.new(request: { id: 7 })
    instance << handler
    events = []
    instance.handlers.define_singleton_method(:values) do
      events << :values
      super()
    end
    instance.on_completion { |handlers| events << handlers.map { _1.request.fetch(:id) } } if has_callback
    [instance.process_response(id: 7, result: :ok), events, handler.result]
  end
end
unchanged = [[true, [], :ok], [true, [:values, [7]], :ok]]
eager = [[true, [:values], :ok], [true, [:values, [7]], :ok]]
abort count.inspect unless count == [unchanged, unchanged, eager]
puts "Verified Steep's completion argument under the nil guard; the eager form added one Hash read."

require "rbs/cli"
require "rbs/cli/validate"

validation = RBS::CLI::Validate
validation_source = File.read(validation.instance_method(:validate_type_alias).source_location.first)
info = SafeNavigation.pinned_site(validation_source)
literal = SafeNavigation.argument(validation_source, info).location
statement = SafeNavigation.definition(validation_source, info).body.breadth_first_search do |node|
  node.is_a?(Prism::CallNode) && node.name == :validate_type_params
end.location
prefix = validation_source.byteslice(0, statement.start_offset)
validation_edit = prefix + "location_key = :type_params\n" + prefix.lines.last +
  validation_source.byteslice(statement.start_offset...literal.start_offset) + "location_key" +
  validation_source.byteslice(literal.end_offset..)
symbol_proof = SafeNavigation.render(validation_source, validation_edit)
ArithmeticCertificate.replay(symbol_proof)

[
  validation_edit.sub("location_key = :type_params", 'location_key = "type_params"'),
  validation_edit.sub("location_key = :type_params", "location_key = :name")
].each do |mutant|
  SafeNavigation.render(validation_source, mutant)
  abort "accepted a changed location key"
rescue ArgumentError
  next
end

definition = SafeNavigation.definition(validation_edit, info)
validation_variant = RBS.module_eval(<<~RUBY, __FILE__, __LINE__)
  class CLI
    ::Class.new(Validate) do
      #{definition.slice}
    end
  end
RUBY
Dir.mktmpdir("rbs-guarded-symbol") do |dir|
  File.write(File.join(dir, "example.rbs"), "type wrap[A] = Array[A]\n")
  loader = RBS::EnvironmentLoader.new
  loader.add(path: Pathname(dir))
  options = Struct.new(:loader).new(loader)
  outcomes = [validation, validation_variant].map do |klass|
    [true, false].map do |keep_location|
      validator = klass.new(args: [], options:)
      env = validator.instance_variable_get(:@env)
      decl = env.type_alias_decls.fetch(RBS::TypeName.parse("::wrap")).decl
      decl.instance_variable_set(:@location, nil) unless keep_location
      calls = []
      validator.instance_variable_get(:@validator).define_singleton_method(:validate_type_params) do |params, type_name:, location:|
        calls << location&.source if type_name.to_s == "::wrap"
        super(params, type_name:, location:)
      end
      errors = validator.instance_variable_get(:@errors)
      [errors.try { validator.send(:validate_type_alias) }, calls]
    end
  end
  expected = [[0, ["[A]", "[A]"]], [0, [nil, nil]]]
  abort outcomes.inspect unless outcomes == [expected, expected]
end
puts "Verified RBS type-parameter validation after hoisting a symbol, with present and missing locations."

require "rbs/collection/config/lockfile_generator"

generator = RBS::Collection::Config::LockfileGenerator
generator_source = File.read(generator.instance_method(:assign_gem).source_location.first)
generator_edited = generator_source.sub('          src_data = entry&.fetch("source", nil)',
                                        "          source_key = \"source\"\n          src_data = entry&.fetch(source_key, nil)")
generator_proof = SafeNavigation.render(generator_source, generator_edited)
ArithmeticCertificate.replay(generator_proof)
thawed = generator_edited.sub("frozen_string_literal: true", "frozen_string_literal: false")
[
  thawed,
  generator_edited.sub('source_key = "source"', 'source_key = +"source"'),
  generator_edited.sub('source_key = "source"', 'source_key = "ignore"')
].each do |mutant|
  abort "mutation did not change the generator input" if mutant == generator_edited
  SafeNavigation.render(generator_source, mutant)
  abort "accepted a changed frozen string extraction"
rescue ArgumentError
  next
end

info = SafeNavigation.pinned_site(generator_source)
generator_variants = [generator_edited, thawed].map do |source|
  definition = SafeNavigation.definition(source, info)
  pragma = source.lines.first
  generator.class_eval(<<~RUBY, __FILE__, __LINE__)
    #{pragma.chomp}
    ::Class.new(self) do
      #{definition.slice}
    end
  RUBY
end
observed_keys = [generator, *generator_variants].map do |klass|
  [true, false].map do |has_entry|
    instance = klass.allocate
    keys = []
    entry = {}
    entry.define_singleton_method(:fetch) do |key, fallback|
      keys << key
      super(key, fallback)
    end
    entries = has_entry ? { "example" => entry } : {}
    lockfile = Struct.new(:gems).new({ "example" => {} })
    instance.define_singleton_method(:gem_entries) { entries }
    instance.define_singleton_method(:lockfile) { lockfile }
    2.times { instance.send(:assign_gem, name: "example", version: "1", skip: true) }
    keys
  end
end
original_keys, edited_keys, thawed_keys = observed_keys.map { |with_entry, absent| abort absent.inspect unless absent.empty?; with_entry }
abort observed_keys.inspect unless original_keys == edited_keys && edited_keys == thawed_keys &&
                                   edited_keys == %w[source ignore source ignore] &&
                                   original_keys.zip(edited_keys).all? { |a, b| a.frozen? && a.equal?(b) } &&
                                   thawed_keys.none?(&:frozen?) && thawed_keys.map(&:object_id).uniq.size == 4
puts "Verified the RBS lockfile's frozen key, including identity across calls and a mutable-string control."

def observe_mutable_key(body)
  allocated = []
  observer = TracePoint.new(:c_return) do |event|
    if event.method_id == :+@ && event.self.is_a?(String) && event.self == "source"
      allocated << event.return_value
    end
  end
  program = eval("# frozen_string_literal: true\n->(entry) { #{body} }", TOPLEVEL_BINDING, __FILE__, __LINE__)
  results = observer.enable { [program.call(nil), program.call({ "source" => :present })] }
  [results, allocated]
end

guarded_results, guarded_keys = observe_mutable_key('entry&.fetch(+"source", nil)')
eager_results, eager_keys = observe_mutable_key('key = +"source"; entry&.fetch(key, nil)')
abort unless guarded_results == [nil, :present] && eager_results == guarded_results &&
             guarded_keys.size == 1 && eager_keys.size == 2 &&
             (guarded_keys + eager_keys).none?(&:frozen?)
puts "A mutable string hoisted over the nil guard allocated an extra object without changing the return values."

compare_keys = Object.new
compare_keys.define_singleton_method(:same_key) { |first, second| first.equal?(second) }
separate = ->(receiver) { receiver&.same_key(+"source", +"source") }
shared = lambda do |receiver|
  receiver&.same_key((begin
    key = +"source"
    key
  end), key)
end
abort unless [separate.call(nil), shared.call(nil)] == [nil, nil] &&
             [separate.call(compare_keys), shared.call(compare_keys)] == [false, true]
puts "On a present receiver, object identity alone distinguishes allocating twice from sharing a mutable argument."

sharing_original = <<~RUBY
  # frozen_string_literal: true
  class Sample
    def same_key(first, second)
      first.equal?(second)
    end
    def compare(receiver)
      key = "source"
      receiver&.same_key(key, key)
    end
  end
RUBY
sharing_inlined = sharing_original.sub("    key = \"source\"\n", "")
                                  .sub("same_key(key, key)", 'same_key("source", "source")')
selector = "Sample#compare"
[
  [sharing_original, sharing_inlined.sub('same_key("source", "source")', 'same_key("source", "other")')],
  [sharing_original.sub("literal: true", "literal: false"), sharing_inlined.sub("literal: true", "literal: false")]
].each do |before, after|
  SafeNavigation.classify_sharing(before, after, selector)
  abort "accepted a changed or non-interned literal"
rescue ArgumentError
  next
end
Dir.mktmpdir("guarded-sharing") do |dir|
  left, right, evidence = %w[before.rb after.rb proof.lean].map { File.join(dir, _1) }
  File.write(left, sharing_original)
  File.write(right, sharing_inlined)
  cli = [Gem.ruby, File.expand_path("../../script/safe_navigation.rb", __dir__)]
  proof, status = Open3.capture2e(*cli, "issue-sharing", selector, left, right)
  abort proof unless status.success?
  File.write(evidence, proof)
  output, status = Open3.capture2e(*cli, "verify-sharing", selector, left, right, evidence)
  abort output unless status.success? && JSON.parse(output).fetch("scope") == "guarded_frozen_string_sharing"
end
observed = [sharing_original, sharing_inlined].map do |source|
  sample = Module.new.module_eval(source + "\nSample", __FILE__)
  [sample.new.compare(nil), sample.new.compare(sample.new)]
end
abort observed.inspect unless observed == [[nil, true], [nil, true]]
puts "Rechecked snapshots with a shared frozen string inlined twice into the guarded arguments."

block_original = sharing_original.sub("def compare(receiver)", "def compare_all(receivers)")
                                 .sub("receiver&.same_key(key, key)", "receivers.map { |entry| entry&.same_key(key, key) }")
block_inlined = block_original.sub("    key = \"source\"\n", "")
                              .sub("same_key(key, key)", 'same_key("source", "source")')
block_selector = "Sample#compare_all"
[
  [block_original.sub("|entry|", "|entry; key|"), block_inlined.sub("|entry|", "|entry; key|")],
  [block_original, block_inlined.sub(".map {", ".filter {")],
  [block_original, block_inlined.sub("|entry|", "|other|")]
].each do |before, after|
  SafeNavigation.classify_sharing(before, after, block_selector)
  abort "accepted a changed block or binding"
rescue ArgumentError
  next
end
block_plan = SafeNavigation.classify_sharing(block_original, block_inlined, block_selector)
ArithmeticCertificate.replay(SafeNavigation.render(block_original, block_inlined, block_plan))
keys = []
receiver = Object.new
receiver.define_singleton_method(:same_key) do |first, second|
  keys.push(first, second)
  first.equal?(second)
end
results = [block_original, block_inlined].map do |source|
  sample = Module.new.module_eval(source + "\nSample", __FILE__)
  [sample.new.compare_all([]), sample.new.compare_all([nil, receiver, receiver])]
end
abort results.inspect unless results == [[[], [nil, true, true]]] * 2 &&
                             keys.size == 8 && keys.all? { _1.frozen? && _1.equal?(keys.first) }
puts "Verified shared frozen identity through zero, skipped, and repeated block calls."

reflective_class = Class.new(Array) do
  def map(&callback)
    super { callback.binding.local_variable_defined?(:key) }
  end
end
reflected = [block_original, block_inlined].map do |source|
  sample = Module.new.module_eval(source + "\nSample", __FILE__)
  sample.new.compare_all(reflective_class.new([nil]))
end
abort reflected.inspect unless reflected == [[true], [false]]
puts "A map implementation inspecting the block binding can observe removal of the captured local."

yield_original = block_original.sub("def compare_all(receivers)", "def compare_all(first, second)")
                               .sub("receivers.map {", "visit(first, second) {")
                               .sub("  def same_key", "  def visit(first, second)\n    yield first\n    yield second\n  end\n  def same_key")
yield_inlined = yield_original.sub("    key = \"source\"\n", "")
                              .sub("same_key(key, key)", 'same_key("source", "source")')
yield_plan = SafeNavigation.classify_sharing(yield_original, yield_inlined, block_selector)
abort yield_plan.inspect unless yield_plan.first == :yield_sharing
ArithmeticCertificate.replay(SafeNavigation.render(yield_original, yield_inlined, yield_plan))

[
  ["def visit(first, second)", "def visit(first, second, &block)"],
  ["yield first", "record(first)\n    yield first"],
  ["yield second", "yield first.to_s"]
].each do |from, to|
  SafeNavigation.classify_sharing(yield_original.sub(from, to), yield_inlined.sub(from, to), block_selector)
  abort "accepted a helper outside the direct-yield fragment"
rescue ArgumentError
  next
end

observations = [yield_original, yield_inlined].map do |source|
  sample = Module.new.module_eval(source + "\nSample", __FILE__)
  values = []
  target = Object.new
  target.define_singleton_method(:same_key) do |first, second|
    values << [first, second]
    first.equal?(second)
  end
  subclass = Class.new(sample) do
    def visit(_, _, &callback)
      callback.binding.local_variable_defined?(:key)
    end
  end
  owners = []
  probe = TracePoint.new(:call) { |event| owners << event.defined_class if event.method_id == :visit }
  a, b, reflected = probe.enable do
    [sample.new.compare_all(nil, target), sample.new.compare_all(target, nil), subclass.new.compare_all(nil, target)]
  end
  abort owners.inspect unless owners == [sample, sample, subclass]
  [a, b, values.map { |first, second| first.equal?(second) }, reflected]
end
abort observations.inspect unless observations == [[true, nil, [true, true], true],
                                                  [true, nil, [true, true], false]]
puts "Traced the direct-yield helper's owner and reproduced a closure observation under changed runtime dispatch."

unicode_yield = [yield_original, yield_inlined].map do |source|
  source.sub("class Sample", "# 🍀\nclass Sample").gsub('"source"', '"お茶🍀"')
end
unicode_plan = SafeNavigation.classify_sharing(*unicode_yield, block_selector)
ArithmeticCertificate.replay(SafeNavigation.render(*unicode_yield, unicode_plan))
begin
  changed_literal = unicode_yield.last.sub('"お茶🍀"', '"お茶"')
  SafeNavigation.classify_sharing(unicode_yield.first, changed_literal, block_selector)
  abort "accepted a changed Unicode literal"
rescue ArgumentError
  # A changed argument is outside the proof, irrespective of its display width.
end
puts "Replayed a UTF-8 direct-yield snapshot and rejected a changed code point."

allocated_original = yield_original.sub("class Sample\n  def visit(first, second)\n    yield first\n    yield second\n  end",
                                       "class YieldHelper\n  def visit(first, second)\n    yield first\n    yield second\n  end\nend\n\nclass Sample")
                                   .sub("    visit(first, second)", "    runner = YieldHelper.new\n    runner.visit(first, second)")
allocated_inlined = allocated_original.sub("    key = \"source\"\n", "")
                                     .sub("same_key(key, key)", 'same_key("source", "source")')
allocated_plan = SafeNavigation.classify_sharing(allocated_original, allocated_inlined, block_selector)
abort allocated_plan.inspect unless allocated_plan.first == :allocated_yield_sharing
ArithmeticCertificate.replay(SafeNavigation.render(allocated_original, allocated_inlined, allocated_plan))

[
  [allocated_original, allocated_inlined.sub("runner = YieldHelper.new", "runner = OtherHelper.new")],
  [allocated_original, allocated_inlined.sub("runner.visit", "other.visit")],
  [allocated_original, allocated_inlined].map do |source|
    source.sub("class YieldHelper\n", "class YieldHelper\n  def initialize; end\n")
  end
].each do |before, after|
  SafeNavigation.classify_sharing(before, after, block_selector)
  abort "accepted a changed or unsupported allocation"
rescue ArgumentError
  next
end
observed_allocation = [allocated_original, allocated_inlined].map do |source|
  world = Module.new
  world.module_eval(source, __FILE__)
  sample = world.const_get(:Sample)
  normal = sample.new.compare_all(nil, sample.new)
  helper = world.const_get(:YieldHelper)
  substitute = Class.new(helper) do
    def visit(_, _, &callback)
      callback.binding.local_variable_defined?(:key)
    end
  end
  helper.define_singleton_method(:new) { substitute.allocate }
  [normal, sample.new.compare_all(nil, sample.new)]
end
abort observed_allocation.inspect unless observed_allocation == [[true, true], [true, false]]
puts "Verified a locally allocated yield helper and replayed an observable replacement of its constructor."
