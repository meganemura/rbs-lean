# frozen_string_literal: true

require_relative "../../script/bound_rename"

# Reproduce the method-level workaround in Tydy's rename-type-param
# comparison using the installed gem, without invoking the refactoring CLI.
[:upper, :lower].product(BoundRename::FORMS.values).each do |role, form|
  sig = "class Pair[A]\n  def initialize: [A, B #{BoundRename::ROLES.fetch(role)} #{form}] (A, B) -> void\nend\n"
  method = BoundRename.parse(sig).members.first.overloads.first.method_type
  names = method.type_params.each_index.map { |i| :"$#{i}" }
  subst = RBS::Substitution.build(method.type_param_names, names.map { RBS::Types::Variable.build(_1) })
  rewritten = method.map_type_bound { _1.sub(subst) }
  params = RBS::AST::TypeParam.rename(rewritten.type_params, new_names: names)
  ref = BoundRename.reference(params.last, role, BoundRename.scope(params, :methodParam))
  raise "lost method slot" unless ref[:slot] == [:methodParam, 0] && ref[:name] == "$0"
end

rows = BoundRename.observations
rows.each do |mode, report|
  raise "version drift" unless report[:version] == RBS::VERSION
  raise "wrong corpus" unless report[:classes].size == 9 && report[:methods].size == 6
  negative = report[:negative]
  raise negative.inspect unless negative[:reopening] == "mismatch" && !negative[:comparison][:bound] &&
    negative[:comparison][:after][:slot] == ["classParam", 1]

  report[:classes].each do |row|
    stale = mode == :installed && row[:form] == "direct"
    name = stale ? "A" : "P"
    role = BoundRename::ROLES.fetch(row[:role].to_sym)
    expression = BoundRename::FORMS.fetch(row[:form].to_sym).sub(/\bA\b/, name)
    raise row.inspect unless row[:output] == ["P", "Q #{role} #{expression}"]
    check = row.fetch(:comparison)
    raise row.inspect unless check[:same_spelling] == stale && check[:bound] == !stale &&
      check[:before][:slot] == ["classParam", 0] &&
      check[:after][:slot] == (stale ? nil : ["classParam", 0])
    raise row.inspect unless row[:reopening] == (stale ? "mismatch" : "accepted")
  end

  report[:methods].each do |row|
    capture = mode == :installed && row[:form] == "direct"
    check = row.fetch(:comparison)
    raise row.inspect unless check[:same_spelling] == capture && check[:bound] == !capture &&
      check[:before][:slot] == ["methodParam", 0] &&
      check[:after][:slot] == [capture ? "classParam" : "methodParam", 0]
    fresh = check[:after][:scope].fetch(1).first
    raise row.inspect unless fresh != "A" && check[:after][:name] == (capture ? "A" : fresh)
  end
end

Dir.mktmpdir do |dir|
  path = File.join(dir, "BoundRenameProbe.lean")
  File.write(path, BoundRename.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end
puts "RBS #{RBS::VERSION} missed three root variables on reopening and captured two method variables in .new."
puts "Root substitution preserved all 15 bindings. Both implementations rejected a changed dependency."
