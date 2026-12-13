#!/bin/sh
# This gate needs Lean and Ruby only. The pinned checker comparisons run separately.
set -eu
cd "$(dirname "$0")/.."

lake build
lake env lean script/Audit.lean
for example in test/*.lean; do
  echo "Checking $example"
  lake env lean -DwarningAsError=true "$example"
done
ruby test/cli.rb
ruby test/scalar_cli.rb
ruby test/union_records.rb
ruby test/intersections.rb
ruby test/observations_cli.rb
ruby test/enum_cli.rb
ruby test/method_cli.rb
ruby test/tuple_cli.rb
ruby test/array_cli.rb
ruby test/origins_cli.rb
ruby test/binding_cli.rb
ruby test/call_shape_cli.rb
ruby test/arithmetic_cli.rb
ruby test/piecewise_cli.rb
ruby test/guarded_price_cli.rb
ruby test/price_lookup_cli.rb
ruby test/generic_reader_cli.rb
ruby test/reader_swap_cli.rb
ruby test/swap_sites_cli.rb
ruby test/type_argument_pairs_cli.rb
ruby test/keyword_readers_cli.rb
ruby test/constructed_reader_cli.rb
ruby test/keyword_update_cli.rb
ruby test/constant_location_mixins.rb
