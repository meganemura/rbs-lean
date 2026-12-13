# frozen_string_literal: true

# Marker#call is the callback, extracted from Basket#publish.
# It is run on its own before that record is used as the cleanup's callback.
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

    def call(items, argument)
      items[0] = "temporary"
      items[1] = "persistent"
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

def load_scope
  scope = Module.new
  scope.module_eval(BODY + PUBLISH)
  scope
end

def alone(scope, failure, argument)
  items = ["c", "c"]
  marker = scope::Marker.new(failure)
  begin
    result = marker.call(items, argument)
    { "array" => items.dup, "exit" => result.to_s, "frozen" => items.frozen? }
  rescue RuntimeError => error
    { "array" => items.dup, "exit" => "raised", "message" => error.message,
      "same" => error.equal?(failure), "frozen" => items.frozen? }
  end
end

def publish(scope, failure, value)
  items = ["a", "b"]
  calls = 0
  marker = scope::Marker.new(failure)
  original = marker.method(:call)
  marker.define_singleton_method(:call) do |items_arg, argument|
    calls += 1
    original.call(items_arg, argument)
  end
  begin
    result = scope::Basket.new.publish(marker, items, value)
    { "array" => items.dup, "exit" => result.to_s, "calls" => calls, "frozen" => items.frozen? }
  rescue RuntimeError => error
    { "array" => items.dup, "exit" => "raised", "message" => error.message,
      "same" => error.equal?(failure), "calls" => calls, "frozen" => items.frozen? }
  rescue ArgumentError
    { "array" => items.dup, "exit" => "guard", "calls" => calls, "frozen" => items.frozen? }
  end
end

def scarp
  Dir.mktmpdir("callback-body") do |dir|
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

scope = load_scope
failure = RuntimeError.new("consumer")
marked = ["temporary", "persistent"]
abort alone(scope, nil, "c").inspect unless alone(scope, nil, "c") == {
  "array" => marked, "exit" => "returned", "frozen" => false
}
abort alone(scope, nil, "other").inspect unless alone(scope, nil, "other") == {
  "array" => marked, "exit" => "returned", "frozen" => false
}
abort alone(scope, failure, "c").inspect unless alone(scope, failure, "c") == {
  "array" => marked, "exit" => "raised", "message" => "consumer", "same" => true, "frozen" => false
}
abort publish(scope, nil, "c").inspect unless publish(scope, nil, "c") == {
  "array" => ["a", "persistent"], "exit" => "returned", "calls" => 1, "frozen" => false
}
abort publish(scope, failure, "c").inspect unless publish(scope, failure, "c") == {
  "array" => ["a", "persistent"], "exit" => "raised", "message" => "consumer",
  "same" => true, "calls" => 1, "frozen" => false
}
abort publish(scope, nil, nil).inspect unless publish(scope, nil, nil) == {
  "array" => ["a", nil], "exit" => "guard", "calls" => 0, "frozen" => false
}
abort publish(scope, failure, nil).inspect unless publish(scope, failure, nil) == {
  "array" => ["a", nil], "exit" => "guard", "calls" => 0, "frozen" => false
}
report = scarp
abort report.inspect unless report.fetch("diagnostics").empty? &&
  report.fetch("calls") == [["[]=", "::String"], ["[]=", "::String"], ["raise", "bot"]]

File.write(ARGV.fetch(0), <<~LEAN)
  import Rbs.CallbackBody
  namespace CallbackBodyReplay
  open Rbs.CallbackBody
  example : runBody .returned seen = (marked, .ok "returned") := body_marks_both
  example : runBody .raised seen = (marked, .error "consumer") := raised_marks_both
  example : judge .raised .returned = .different := raised_is_not_returned
  end CallbackBodyReplay
LEAN
