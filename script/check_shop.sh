#!/bin/sh
# These are trusted checkouts. The caller installs the three locked bundles.
set -eu
root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
railscan=$(CDPATH='' cd -- "${1:-$root/.integration/railscan}" && pwd)
tydy=$(CDPATH='' cd -- "${2:-$root/.integration/tydy}" && pwd)
tydy_lean="$tydy/verification/lean"
if [ ! -f "$tydy_lean/lean-toolchain" ]; then
  tydy_lean="$tydy/verification/rename"
fi
cd "$root"
export BUNDLE_FROZEN=true
unset BUNDLE_GEMFILE
cmp lean-toolchain "$tydy_lean/lean-toolchain"
lake build
(cd "$tydy_lean" && lake build)
BUNDLE_GEMFILE="$root/test/observations/Gemfile" ruby -S bundle exec ruby test/enum/check.rb "$railscan"
BUNDLE_GEMFILE="$root/test/observations/Gemfile" ruby -S bundle exec ruby test/reader/coverage.rb --check "$railscan/test/fixture/shop"
ruby script/reader_split_demo.rb "$railscan" "$tydy"
ruby script/reader_split_demo.rb --live "$railscan" "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/local_edits.rb "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/nested_edits.rb "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/tuple/edit_replay.rb "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/binding_inline.rb "$tydy"
BUNDLE_GEMFILE="$root/test/observations/Gemfile" ruby -S bundle exec ruby test/method/shape_shop.rb "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/arithmetic_edit.rb "$tydy"
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/use_map.rb
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/validate_use.rb
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/type_bounds.rb --rbs-only
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/use_self_type.rb
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/bound_tree.rb
BUNDLE_GEMFILE="$tydy/Gemfile" ruby -S bundle exec ruby test/method/bound_rename.rb
