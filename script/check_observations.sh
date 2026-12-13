#!/bin/sh
# Separate from the proof checks so a changed checker verdict is visible.
set -eu
cd "$(dirname "$0")/.."
export BUNDLE_GEMFILE="$PWD/test/observations/Gemfile"
export BUNDLE_FROZEN=true
ruby -S bundle check
lake build
ruby -S bundle exec ruby script/compare_steep.rb --reduce --check --scarp
ruby -S bundle exec ruby script/compare_runtime.rb --check
ruby -S bundle exec ruby script/compare_scalars.rb --check --scarp
ruby -S bundle exec ruby script/compare_records.rb --check --scarp
ruby -S bundle exec ruby script/compare_intersections.rb --check --scarp --reduce
ruby -S bundle exec ruby test/intersection/replay.rb
ruby -S bundle exec ruby test/reader/check.rb
ruby -S bundle exec ruby test/reader/observe.rb
ruby -S bundle exec ruby test/reader/guard.rb
ruby -S bundle exec ruby test/runtime/record.rb --check
(
  cd test/steep
  ruby -S bundle exec steep check -j1
  ruby -S bundle exec ruby -rscarp -e 'exec(Scarp.command_env, Scarp.executable, "check", "--jobs=1")'
  ruby -e '
    begin
      load "lib/example.rb"
    rescue NoMethodError => e
      raise unless e.receiver.nil? && e.name == :+
      puts "Reproduced nil + 1 after clean Steep and Scarp checks."
    else
      abort "Expected NoMethodError for missing id"
    end
  '
)
ruby -S bundle exec ruby test/enum/adapter.rb
ruby -S bundle exec ruby test/enum/check.rb
ruby -S bundle exec ruby test/method/check.rb
ruby -S bundle exec ruby test/method/overlap.rb
ruby -S bundle exec ruby test/method/nested.rb
ruby -S bundle exec ruby test/method/origins.rb
ruby -S bundle exec ruby test/method/binding.rb
ruby -S bundle exec ruby test/method/call_shape.rb
ruby -S bundle exec ruby test/method/arithmetic.rb
ruby -S bundle exec ruby test/method/piecewise.rb
ruby -S bundle exec ruby test/method/guarded_price.rb
ruby -S bundle exec ruby test/method/price_lookup.rb
ruby -S bundle exec ruby test/method/single_entry.rb
ruby -S bundle exec ruby test/method/reader_swap.rb
ruby -S bundle exec ruby test/method/swap_sites.rb
ruby -S bundle exec ruby test/method/source_position.rb
ruby -S bundle exec ruby test/method/steep_source_position.rb
ruby -S bundle exec ruby test/method/entry_construction.rb
ruby -S bundle exec ruby test/method/constructed_reader.rb
ruby -S bundle exec ruby test/method/keyword_update.rb
ruby -S bundle exec ruby test/method/sorter.rb
ruby -S bundle exec ruby test/method/nested_sorter.rb
ruby -S bundle exec ruby test/method/direct_sorter.rb
ruby -S bundle exec ruby test/method/sorter_buckets.rb
ruby -S bundle exec ruby script/sorter_diagnostics.rb --check
ruby -S bundle exec ruby test/method/sorter_aliases.rb
ruby -S bundle exec ruby test/method/sorter_visibility.rb
ruby -S bundle exec ruby test/method/visibility_edit.rb
ruby -S bundle exec ruby test/method/minimal_visibility.rb
ruby -S bundle exec ruby test/method/sorter_uses.rb
ruby -S bundle exec ruby test/method/arithmetic_certificate.rb
ruby -S bundle exec ruby script/compare_tuples.rb
ruby -S bundle exec ruby test/tuple/store.rb
ruby -S bundle exec ruby script/compare_arrays.rb
(
  cd test/array
  ruby -S bundle exec steep check -j1
  ruby -S bundle exec ruby -rscarp -e 'exec(Scarp.command_env, Scarp.executable, "check", "--jobs=1")'
  ruby -S bundle exec ruby replay.rb
  ruby -S bundle exec ruby replay.rb --hook
)
ruby -S bundle exec ruby test/method/use_map.rb
ruby -S bundle exec ruby test/method/validate_use.rb
ruby -S bundle exec ruby test/method/use_client.rb
ruby -S bundle exec ruby test/method/type_bounds.rb
ruby -S bundle exec ruby test/method/use_self_type.rb
ruby -S bundle exec ruby test/method/bound_tree.rb
ruby -S bundle exec ruby test/method/bound_rename.rb
ruby -S bundle exec ruby test/method/bound_call.rb
ruby -S bundle exec ruby test/method/bound_stages.rb
ruby -S bundle exec ruby test/method/bound_recovery.rb
ruby -S bundle exec ruby test/method/bound_client.rb
ruby -S bundle exec ruby test/method/array_convert.rb
ruby -S bundle exec ruby test/method/array_alias.rb
ruby -S bundle exec ruby test/method/type_arguments.rb
ruby -S bundle exec ruby test/method/type_argument_span.rb
ruby -S bundle exec ruby test/method/type_argument_owner.rb
ruby -S bundle exec ruby test/method/type_argument_guard.rb
ruby -S bundle exec ruby test/method/type_argument_header.rb
ruby -S bundle exec ruby test/method/type_argument_heredoc.rb
ruby -S bundle exec ruby test/method/type_argument_pairs.rb
ruby -S bundle exec ruby test/method/type_argument_edit.rb
ruby -S bundle exec ruby test/method/type_argument_precedence.rb
ruby -S bundle exec ruby test/method/map_specialization.rb
ruby -S bundle exec ruby test/method/type_argument_line_endings.rb
ruby -S bundle exec ruby test/method/type_argument_line_check.rb
ruby -S bundle exec ruby test/method/type_argument_line_inventory.rb
ruby -S bundle exec ruby test/method/extract_assertion.rb
ruby -S bundle exec ruby test/method/extract_context.rb
ruby -S bundle exec ruby test/method/explicit_context.rb
ruby -S bundle exec ruby test/method/nested_context.rb
ruby -S bundle exec ruby test/method/index_overload.rb
ruby -S bundle exec ruby test/method/index_extraction.rb
ruby -S bundle exec ruby test/method/index_order.rb
ruby -S bundle exec ruby test/method/index_exception.rb
ruby -S bundle exec ruby test/method/safe_skip.rb
ruby -S bundle exec ruby test/method/short_circuit.rb
ruby -S bundle exec ruby test/method/block_repeat.rb
ruby -S bundle exec ruby test/method/next_skip.rb
ruby -S bundle exec ruby test/method/type_argument_inventory.rb
ruby -S bundle exec ruby test/method/type_argument_role.rb
ruby -S bundle exec ruby test/method/type_argument_place.rb
ruby -S bundle exec ruby test/method/type_argument_spelling.rb
ruby -S bundle exec ruby test/method/type_argument_comment.rb
ruby -S bundle exec ruby test/method/type_argument_argument.rb
ruby -S bundle exec ruby test/method/type_argument_occurrence.rb
ruby -S bundle exec ruby test/method/type_argument_instantiation.rb
ruby -S bundle exec ruby test/method/type_argument_mismatch.rb
ruby -S bundle exec ruby test/method/mismatch_place.rb
ruby -S bundle exec ruby test/method/mismatch_shift.rb
ruby -S bundle exec ruby test/method/mismatch_gap.rb
ruby -S bundle exec ruby test/method/callback_body.rb
ruby -S bundle exec ruby test/method/length_guard.rb
ruby -S bundle exec ruby test/method/frozen_callback.rb
