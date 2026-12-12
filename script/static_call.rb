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
end

if $PROGRAM_NAME == __FILE__
  abort "Usage: ruby script/static_call.rb Owner#method METHOD.rbs ARGUMENT_TYPE CONSUMER_TYPE" unless ARGV.size == 4
  begin
    selector, path, argument, consumer = ARGV
    row = StaticCall.check(selector, File.binread(path).force_encoding("UTF-8"), argument, consumer)
    puts JSON.generate(row)
    exit(row[:status] == "accepted" ? 0 : 1)
  rescue SystemCallError, RBS::ParsingError, JSON::ParserError, KeyError, TypeError, ArgumentError => e
    puts JSON.generate(status: "unsupported", reason: e.message)
    exit 2
  end
end
