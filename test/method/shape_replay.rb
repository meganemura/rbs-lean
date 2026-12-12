# frozen_string_literal: true

require_relative "../../script/call_shape"

module ShapeReplay
  module_function

  def runtime
    @runtime ||= begin
      env = RBS::Environment.from_loader(RBS::EnvironmentLoader.new).resolve_type_names
      RBS::Test::TypeCheck.new(self_class: Object, builder: RBS::DefinitionBuilder.new(env: env),
                               sample_size: nil, unchecked_classes: [])
    end
  end

  def arguments(fn, witness)
    args = []
    args << witness.fetch("positional") if witness.key?("positional")
    if (kw = witness["keyword"])
      args << { kw.fetch("name").to_sym => kw.fetch("value") }
    end
    valid = true
    shape = runtime.zip_args(args, fn) { |v, param| valid = false unless runtime.value(v, param.type) }
    shape && valid
  end

  def compare(selector, replacement, required, expected)
    report = CallShape.check(selector, replacement, required)
    check = report.fetch(:check)
    abort report.inspect unless check.fetch("failed") == Array(expected) && check.fetch("ok") == expected.nil?
    return if expected.nil?
    a, b = [replacement, required].map { CallShape.parse(_1, selector).last }
    witness = check.fetch("witness")
    abort report.inspect unless arguments(b, witness)
    if expected == "result"
      value = witness.fetch("result")
      abort report.inspect unless arguments(a, witness) && runtime.value(value, a.return_type) &&
                                  !runtime.value(value, b.return_type)
    else
      abort report.inspect if arguments(a, witness) || witness.key?("result")
    end
    witness
  end
end
