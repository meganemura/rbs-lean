# frozen_string_literal: true

# Invoked only by reader_split_demo.rb --live in a temporary copy of the
# trusted shop. Use a separate process and database for the Rails bundle.
require "json"
require_relative "../test/enum/probe"
require File.expand_path("config/environment")
require File.join(ARGV.fetch(0), "lib/railscan/reflect")
out = ARGV.fetch(1)
ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
config = ActiveRecord::Base.connection_db_config
abort "expected isolated SQLite" unless config.adapter == "sqlite3" && config.database == ":memory:"
ActiveRecord::Schema.verbose = false
load Rails.root.join("db/schema.rb")
request = File.join(out, "request.json")
File.write(request, JSON.generate(answers: {}, declared: nil))
Railscan::Reflect.write(File.join(out, "facts.json"), request)
abort "expected NOT NULL" if Order.columns_hash.fetch("status").null
abort "expected identity string enum" unless Order.statuses.to_h == {
  "pending" => "pending", "paid" => "paid", "shipped" => "shipped"
}
rows = []
Order.transaction do
  order = Order.create!(customer: Customer.create!(name: "Sample"), status: "paid")
  rows << { id: "reloaded", value: order.reload.status }
  rows << { id: "new_nil", value: Order.new(status: nil).status }
  order.status = nil
  abort "expected persisted object" unless order.persisted?
  rows << { id: "changed", value: order.status }

  # A writer bypassing normal enum assignment can store an unknown
  # label. Read the actual database row again to exercise deserialization.
  order.reload
  abort "keyword update failed" unless order.update_columns(status: "shipped") && order.reload.status == "shipped"
  abort "string-key update failed" unless order.update_columns("status" => "pending") && order.reload.status == "pending"
  begin
    EnumProbe.new.run(order)
    abort "the enum probe unexpectedly returned"
  rescue NoMethodError => error
    raise unless error.receiver.nil? && error.name == :upcase
  end
  order.reload
  abort "unexpected database row" unless order.status_before_type_cast == "unmapped" &&
                                         order.persisted? && !order.changed?
  rows << { id: "persisted_outside_enum", value: order.status }
  raise ActiveRecord::Rollback
end
abort "expected rollback" unless Order.count.zero?
File.write(File.join(out, "observations.json"), JSON.generate(reader: "Order#status", observations: rows))
