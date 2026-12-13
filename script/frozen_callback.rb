# frozen_string_literal: true

# Marker#call freezes the array. That fact is observed on its own
# before publish uses it. Cleanup then raises FrozenError and
# leaves the array as the body left it.
require "json"
require "open3"
require "tmpdir"
require "fileutils"

CHECKOUT = "/agent/repos/scarp/target/debug/scarp"

BODY = <<~RUBY
  class Marker
    def initialize(failure)
      @failure = failure
    end

    def call(items, _argument)
      items.freeze
      raise @failure if @failure
      :returned
    end
  end
RUBY

PUBLISH = <<~RUBY
  class Basket
    def replace(items, value)
      raise ArgumentError if value.nil?
      items[0] = value
    end

    def publish(text, items, value)
      saved = items[0]
      begin
        items[1] = value
        replace(items, value)
        text.call(items, items[0])
      ensure
        items[0] = saved
      end
    end
  end
RUBY

SIGNATURE = <<~RBS
  class Marker
    @failure: untyped
    def initialize: (untyped failure) -> void
    def call: (Array[String] items, String argument) -> Symbol
  end
RBS

def alone(failure)
  scope = Module.new
  scope.module_eval(BODY)
  items = ["c", "c"]
  begin
    result = scope::Marker.new(failure).call(items, "c")
    { "array" => items.dup, "exit" => result.to_s, "frozen" => items.frozen? }
  rescue RuntimeError => error
    { "array" => items.dup, "exit" => "raised", "same" => error.equal?(failure), "frozen" => items.frozen? }
  end
end

def publish(failure)
  scope = Module.new
  scope.module_eval(BODY + PUBLISH)
  items = ["a", "b"]
  begin
    result = scope::Basket.new.publish(scope::Marker.new(failure), items, "c")
    { "array" => items.dup, "exit" => result.to_s, "frozen" => items.frozen? }
  rescue FrozenError => error
    { "array" => items.dup, "exit" => "FrozenError", "frozen" => items.frozen?,
      "cause" => error.cause&.class&.name, "same" => !failure.nil? && error.cause.equal?(failure) }
  end
end

def scarp
  Dir.mktmpdir("frozen-callback") do |dir|
    FileUtils.mkdir_p(File.join(dir, "sig"))
    File.write(File.join(dir, "sig/marker.rbs"), SIGNATURE)
    File.write(File.join(dir, "probe.rb"), BODY)
    File.write(File.join(dir, "Steepfile"), "target :app do\n  signature \"sig\"\n  check \"probe.rb\"\nend\n")
    out, err, status = Open3.capture3(CHECKOUT, "check", "--format=json", "--calls", "--jobs=1", chdir: dir)
    abort err unless [0, 1].include?(status.exitstatus) && out.start_with?("{")
    file = JSON.parse(out).fetch("files").find { _1["path"] == "probe.rb" }
    {
      "diagnostics" => file.fetch("diagnostics").map { _1.fetch("code") },
      "calls" => file.fetch("calls").map { |call| [call.fetch("method_name"), call.fetch("return_type")] }
    }
  end
end

failure = RuntimeError.new("consumer")
kept = ["c", "c"]
abort alone(nil).inspect unless alone(nil) == { "array" => kept, "exit" => "returned", "frozen" => true }
abort alone(failure).inspect unless alone(failure) == {
  "array" => kept, "exit" => "raised", "same" => true, "frozen" => true
}
abort publish(nil).inspect unless publish(nil) == {
  "array" => kept, "exit" => "FrozenError", "frozen" => true, "cause" => nil, "same" => false
}
abort publish(failure).inspect unless publish(failure) == {
  "array" => kept, "exit" => "FrozenError", "frozen" => true, "cause" => "RuntimeError", "same" => true
}
report = scarp
abort report.inspect unless report.fetch("diagnostics").empty? &&
  report.fetch("calls") == [["freeze", "::Array[::String]"], ["raise", "bot"]]

File.write(ARGV.fetch(0), <<~LEAN)
  import Rbs.FrozenCallback
  namespace FrozenCallbackReplay
  open Rbs.FrozenCallback
  example : judge true = .kept := frozen_is_not_restored
  example : judge false = .restored := open_array_restores
  end FrozenCallbackReplay
LEAN
