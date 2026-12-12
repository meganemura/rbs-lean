# frozen_string_literal: true

# Both the expression's static type and the consumer requirement are
# supplied by the caller. This adapter does not infer Ruby expression types.
require_relative "method"

module StaticCall
  module_function

  def check(selector, signature, argument, consumer)
    request = { id: selector, method: MethodContract.parse(signature, selector),
                argument: Reader.domain(Scalars.parse(argument)), consumer: Reader.domain(Scalars.parse(consumer)) }
    row = oracle([request], "--static-call").first
    status = if row.fetch("ok")
               "accepted"
             elsif row.fetch("selected").nil?
               "no_overload"
             else
               "incompatible"
             end
    { status:, scope: "first_covering_supplied_type", method: selector, argument:, consumer:,
      check: row.except("id"), sha256: Digest::SHA256.hexdigest(signature) }
  end

  def edit(selector, signature, before, after)
    request = { id: selector, method: MethodContract.parse(signature, selector),
                before: Reader.domain(Scalars.parse(before)), after: Reader.domain(Scalars.parse(after)) }
    row = oracle([request], "--static-edit").first
    status = { [] => "preserved", ["no_baseline"] => "no_baseline",
               ["no_overload"] => "lost_overload", ["result"] => "incompatible" }.fetch(row.fetch("failed"))
    { status:, scope: "all_previous_static_consumers", method: selector, before:, after:,
      check: row.except("id"), sha256: Digest::SHA256.hexdigest(signature) }
  end
end

if $PROGRAM_NAME == __FILE__
  edit = ARGV.shift if ARGV.first == "--edit"
  unless ARGV.size == 4
    abort "Usage: ruby script/static_call.rb Owner#method METHOD.rbs ARGUMENT_TYPE CONSUMER_TYPE\n" \
          "       ruby script/static_call.rb --edit Owner#method METHOD.rbs BEFORE_TYPE AFTER_TYPE"
  end
  begin
    selector, path, a, b = ARGV
    signature = File.binread(path).force_encoding("UTF-8")
    row = edit ? StaticCall.edit(selector, signature, a, b) : StaticCall.check(selector, signature, a, b)
    puts JSON.generate(row)
    exit 2 if row[:status] == "no_baseline"
    exit(row.fetch(:check).fetch("ok") ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
