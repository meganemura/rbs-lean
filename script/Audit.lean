import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Main
import Rbs.IndexedOrAssign
import Rbs.SafeNavigation
import Rbs.SorterBuckets
import Rbs.SorterAliases
import Rbs.SorterVisibility
import Rbs.SorterUses
import Rbs.UseMap
import Rbs.UseClient
import Rbs.TypeBounds
import Rbs.BoundTree
import Rbs.BoundRename
import Rbs.BoundCall
import Rbs.BoundStages
import Rbs.BoundRecovery
import Rbs.BoundClient
import Rbs.ArrayConvert
import Rbs.ArrayAlias
import Rbs.AssertionWrite
import Rbs.EmptyContext
import Rbs.IdContext
import Rbs.NestedContext
import Rbs.IndexOverload
import Rbs.IndexExtraction
import Rbs.IndexOrder
import Rbs.IndexException
import Rbs.SafeSkip
import Rbs.ShortCircuit
import Rbs.BlockRepeat
import Rbs.NextSkip
import Rbs.TypeArguments
import Rbs.TypeArgumentSpan
import Rbs.TypeArgumentOwner
import Rbs.TypeArgumentGuard
import Rbs.TypeArgumentPrecedence
import Rbs.TypeArgumentHeader
import Rbs.TypeArgumentRange
import Rbs.TypeArgumentPairs
import Rbs.TypeArgumentInventory
import Rbs.TypeArgumentRole
import Rbs.TypeArgumentPlace
import Rbs.TypeArgumentSpelling
import Rbs.TypeArgumentComment
import Rbs.TypeArgumentArgument
import Rbs.TypeArgumentOccurrence
import Rbs.TypeArgumentInstantiation
import Rbs.ReturnExchange
import Rbs.MismatchPlace
import Rbs.MismatchShift
import Rbs.MismatchGap
import Rbs.CallbackBody
import Rbs.LengthGuard
import Rbs.FrozenCallback
import Rbs.TypeArgumentMismatch
import Rbs.EditTransport
import Rbs.ConstantLocation
import Rbs.SiblingLine
import Rbs.MixinSuper
import Rbs.MapSpecialization
import Rbs.SourcePosition
import Rbs.LineEndings

open Lean

-- Check the kernel declarations loaded by the executable. Module ownership
-- includes private helpers and declarations outside namespace Rbs.
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- A deleted result must not silently shrink the set of verified claims.
  for claim in #[``Rbs.checkSpec_iff, ``Rbs.failure_iff, ``Rbs.Multi.verdict_spec,
                 ``Rbs.Alignment.input_error_iff, ``Rbs.Alignment.aligned_unique,
                 ``Rbs.Alignment.aligned_field, ``Rbs.Alignment.verdict_iff,
                 ``Rbs.Alignment.verdict_witness, ``Rbs.ScalarExpr.observations_iff,
                 ``Rbs.ScalarExpr.checkSpec_iff, ``Rbs.ScalarExpr.witness_valid,
                 ``Rbs.ScalarExpr.witness_some_iff, ``Rbs.ScalarExpr.sample_accepts,
                 ``Rbs.ScalarExpr.probe_iff, ``Rbs.scalar_preserved, ``Rbs.base_iff,
                 ``Rbs.Intersection.observations_iff, ``Rbs.Intersection.witness_none_iff,
                 ``Rbs.Intersection.witness_valid, ``Rbs.Intersection.witness_some_iff,
                 ``Rbs.Intersection.atom_iff, ``Rbs.Intersection.isEmpty_iff,
                 ``Rbs.Intersection.empty_source, ``Rbs.Reader.accepts_iff,
                 ``Rbs.Reader.inclusion_iff, ``Rbs.Reader.agreement_iff, ``Rbs.Reader.checkSpec_iff,
                 ``Rbs.Reader.consumer_witness, ``Rbs.Reader.rejected_consumer,
                 ``Rbs.Reader.rejection_iff, ``Rbs.Reader.rejections_empty_iff,
                 ``Rbs.Reader.compatible_observation_iff, ``Rbs.Reader.lowerBound_iff,
                 ``Rbs.Reader.least_iff, ``Rbs.Reader.possible_iff, ``Rbs.Reader.observation_blocks,
                 ``Rbs.Reader.saved_blocks, ``Rbs.Reader.nonNil_iff, ``Rbs.Reader.guarded_values_iff,
                 ``Rbs.Reader.guardedPossible_iff, ``Rbs.Reader.captured_safe,
                 ``Rbs.Reader.repeated_iff, ``Rbs.EnumWrite.unknown_fresh,
                 ``Rbs.EnumWrite.probes_iff, ``Rbs.EnumWrite.witness_none_iff,
                 ``Rbs.EnumWrite.witness_valid, ``Rbs.EnumWrite.unrestricted_iff,
                 ``Rbs.EnumCall.permitted_iff, ``Rbs.EnumCall.possible_iff,
                 ``Rbs.EnumCall.compose, ``Rbs.EnumCall.blocked,
                 ``Rbs.Intersection.representative, ``Rbs.Method.probes_iff,
                 ``Rbs.Method.witness_none_iff, ``Rbs.Method.witness_valid,
                 ``Rbs.Method.singleton_iff, ``Rbs.Method.trans,
                 ``Rbs.Method.of_perm, ``Rbs.Method.adjoin_iff, ``Rbs.Method.pair_iff,
                 ``Rbs.Method.first_refines_union, ``Rbs.Method.Policy.probes_iff,
                 ``Rbs.Method.Policy.witness_none_iff, ``Rbs.Method.Policy.witness_valid,
                 ``Rbs.Method.trust_first_iff, ``Rbs.Method.trust_first_witness,
                 ``Rbs.Origins.relay_iff,
                 ``Rbs.GenericArray.store_iff, ``Rbs.GenericArray.read_iff,
                 ``Rbs.GenericArray.storeWith_length, ``Rbs.GenericArray.isOverwrite_iff,
                 ``Rbs.GenericArray.store_selector,
                 ``Rbs.IndexedOrAssign.cached_preserves,
                 ``Rbs.IndexedOrAssign.continued_preserves,
                 ``Rbs.SafeNavigation.eager_iff,
                 ``Rbs.SafeNavigation.binding_inside_preserves,
                 ``Rbs.SafeNavigation.literal_default_preserves,
                 ``Rbs.SafeNavigation.allocation_eager_iff,
                 ``Rbs.SafeNavigation.sharing_changes_identity,
                 ``Rbs.SafeNavigation.literal_sharing_preserves,
                 ``Rbs.SafeNavigation.literal_block_preserves,
                 ``Rbs.SafeNavigation.literal_yields_preserve,
                 ``Rbs.SafeNavigation.literal_allocated_driver_preserves,
                 ``Rbs.GenericArray.witness_none_iff, ``Rbs.GenericArray.witness_valid,
                 ``Rbs.GenericArray.guardedStore_iff, ``Rbs.GenericArray.guardedStoreSafe_iff,
                 ``Rbs.Tuple.same_cleanup, ``Rbs.Tuple.frozen_exit,
                 ``Rbs.CallbackBody.callback_sees_both_writes,
                 ``Rbs.CallbackBody.body_marks_both,
                 ``Rbs.CallbackBody.raised_marks_both,
                 ``Rbs.CallbackBody.argument_unused,
                 ``Rbs.CallbackBody.returning_cleanup,
                 ``Rbs.CallbackBody.raised_cleanup,
                 ``Rbs.CallbackBody.nil_skips,
                 ``Rbs.CallbackBody.same_exit,
                 ``Rbs.CallbackBody.raised_is_not_returned,
                 ``Rbs.LengthGuard.guard_covers_the_store,
                 ``Rbs.LengthGuard.empty_reaches_the_open_store,
                 ``Rbs.LengthGuard.covered,
                 ``Rbs.LengthGuard.open_store,
                 ``Rbs.LengthGuard.guarded_integer_store,
                 ``Rbs.LengthGuard.open_integer_store,
                 ``Rbs.FrozenCallback.seen_before_the_body,
                 ``Rbs.FrozenCallback.frozen_keeps,
                 ``Rbs.FrozenCallback.frozen_keeps_the_error,
                 ``Rbs.FrozenCallback.writable_restores,
                 ``Rbs.FrozenCallback.frozen_cleanup,
                 ``Rbs.FrozenCallback.raised_and_frozen,
                 ``Rbs.FrozenCallback.frozen_is_not_restored,
                 ``Rbs.FrozenCallback.open_array_restores,
                 ``Rbs.Tuple.same_consumer, ``Rbs.Tuple.bypass_consumer, ``Rbs.Tuple.consumer_raised,
                 ``Rbs.Tuple.unwind_iff, ``Rbs.Tuple.restored_slot, ``Rbs.Tuple.restore_contract,
                 ``Rbs.Tuple.guardFailure_iff, ``Rbs.Tuple.guarded_iff, ``Rbs.Tuple.guarded_store_iff,
                 ``Rbs.Tuple.deliver_tags, ``Rbs.Tuple.tags_iff, ``Rbs.Tuple.trace_iff,
                 ``Rbs.Tuple.observation_iff,
                 ``Rbs.Tuple.image_iff, ``Rbs.Tuple.prepare_iff,
                 ``Rbs.Tuple.forward_iff, ``Rbs.Tuple.set_iff, ``Rbs.Tuple.store_iff,
                 ``Rbs.Tuple.check_iff, ``Rbs.Tuple.read_failure, ``Rbs.Tuple.write_failure,
                 ``Rbs.Tuple.witness_none_iff, ``Rbs.Tuple.witness_valid, ``Rbs.Tuple.writes_iff,
                 ``Rbs.Tuple.shared_iff, ``Rbs.Tuple.change_none_iff, ``Rbs.Tuple.change_valid,
                 ``Rbs.Origins.initial_at, ``Rbs.Origins.run_map, ``Rbs.Origins.execute_map,
                 ``Rbs.Origins.positions_iff, ``Rbs.Origins.unbound_iff,
                 ``Rbs.GuardedPrice.witness_valid, ``Rbs.GuardedPrice.witness_none_iff,
                 ``Rbs.GuardedPrice.dispatch_safe,
                 ``Rbs.ConstructedReader.from_source, ``Rbs.ConstructedReader.identity_iff,
                 ``Rbs.ConstructedReader.transfer_iff, ``Rbs.ConstructedReader.all_arguments_iff,
                 ``Rbs.ConstructedReader.reader_sound,
                 ``Rbs.KeywordUpdate.replay, ``Rbs.KeywordUpdate.matches_iff, ``Rbs.KeywordUpdate.extremes_iff,
                 ``Rbs.UpdatePair.call_iff, ``Rbs.UpdatePair.compose, ``Rbs.UpdatePair.preserves_iff,
                 ``Rbs.UpdatePair.sameAfter_iff, ``Rbs.UpdatePair.allContinuations_iff,
                 ``Rbs.SorterUses.forwarded, ``Rbs.SorterUses.reference_iff,
                 ``Rbs.SorterUses.missing, ``Rbs.SorterUses.rebound,
                 ``Rbs.UseMap.last_match, ``Rbs.UseMap.final_alias,
                 ``Rbs.UseMap.target_iff, ``Rbs.UseMap.acceptable_iff,
                 ``Rbs.UseMap.checked_iff, ``Rbs.UseMap.dangling_iff, ``Rbs.UseMap.afterChecks_iff,
                 ``Rbs.UseClient.result_iff, ``Rbs.UseClient.check_iff, ``Rbs.UseClient.preserves_iff,
                 ``Rbs.TypeBounds.present_iff, ``Rbs.TypeBounds.sufficient_iff,
                 ``Rbs.TypeBounds.missing_iff, ``Rbs.TypeBounds.omitted_iff,
                 ``Rbs.BoundTree.count_walk, ``Rbs.BoundTree.exactSites_iff, ``Rbs.BoundTree.sufficient,
                 ``Rbs.BoundRename.check_iff, ``Rbs.BoundRename.renamed_iff,
                 ``Rbs.BoundCall.arity_iff, ``Rbs.BoundCall.accepted_iff, ``Rbs.BoundCall.capture_iff,
                 ``Rbs.BoundStages.applied_iff, ``Rbs.BoundStages.both_iff, ``Rbs.BoundStages.fixed,
                 ``Rbs.BoundRecovery.valid_iff, ``Rbs.BoundRecovery.gap_iff,
                 ``Rbs.BoundRecovery.unsupported_iff, ``Rbs.BoundRecovery.supported_iff,
                 ``Rbs.BoundClient.sites_iff, ``Rbs.BoundClient.delivered_iff, ``Rbs.BoundClient.ok_iff,
                 ``Rbs.BoundClient.same_result, ``Rbs.BoundClient.relocate_iff, ``Rbs.BoundClient.valid_ok,
                 ``Rbs.ArrayConvert.witness_some, ``Rbs.ArrayConvert.witness_none_iff,
                 ``Rbs.ArrayConvert.forward_iff, ``Rbs.ArrayConvert.unresolved_iff,
                 ``Rbs.ArrayAlias.original_iff, ``Rbs.ArrayAlias.conforms_iff, ``Rbs.ArrayAlias.preserves_iff,
                 ``Rbs.ArrayAlias.check_iff, ``Rbs.ArrayAlias.shared_witness,
                 ``Rbs.AssertionWrite.accepts_append_with_assertion, ``Rbs.AssertionWrite.rejects_append_without_assertion,
                 ``Rbs.EmptyContext.empty_fits, ``Rbs.EmptyContext.distinct_write_domains,
                 ``Rbs.IdContext.project_iff, ``Rbs.IdContext.same_type,
                 ``Rbs.NestedContext.inferred_outer, ``Rbs.NestedContext.unknown_inner,
                 ``Rbs.NestedContext.conflict_iff, ``Rbs.NestedContext.same_inner,
                 ``Rbs.IndexOverload.selected_argument, ``Rbs.IndexOverload.mixed_rejected,
                 ``Rbs.IndexOverload.same_declared_result,
                 ``Rbs.IndexExtraction.same_argument, ``Rbs.IndexExtraction.index_prefix,
                 ``Rbs.IndexOrder.literal_preserves, ``Rbs.IndexOrder.recorded_original,
                 ``Rbs.IndexOrder.recorded_extracted, ``Rbs.IndexOrder.recorded_differs,
                 ``Rbs.IndexException.pure_predecessor_preserves,
                 ``Rbs.IndexException.failing_predecessor_skips_operand,
                 ``Rbs.IndexException.failing_predecessor_changes_error,
                 ``Rbs.IndexException.literal_preserves,
                 ``Rbs.IndexException.failing_original_state,
                 ``Rbs.IndexException.failing_extracted_state,
                 ``Rbs.IndexException.failing_same_outcome,
                 ``Rbs.IndexException.failing_events_differ,
                 ``Rbs.IndexException.failing_differs,
                 ``Rbs.IndexException.failing_original,
                 ``Rbs.IndexException.failing_extracted,
                 ``Rbs.SafeSkip.symbol_is_quiet, ``Rbs.SafeSkip.symbol_preserves,
                 ``Rbs.SafeSkip.absent_skips, ``Rbs.SafeSkip.forced_absent,
                 ``Rbs.SafeSkip.absent_events_differ, ``Rbs.SafeSkip.present_effect_preserves,
                 ``Rbs.SafeSkip.effect_not_quiet, ``Rbs.SafeSkip.effect_not_preserved,
                 ``Rbs.ShortCircuit.and_false_skips, ``Rbs.ShortCircuit.and_false_hoisted,
                 ``Rbs.ShortCircuit.and_false_differs, ``Rbs.ShortCircuit.and_true_effect,
                 ``Rbs.ShortCircuit.or_true_skips, ``Rbs.ShortCircuit.or_true_hoisted,
                 ``Rbs.ShortCircuit.or_true_differs, ``Rbs.ShortCircuit.or_false_effect,
                 ``Rbs.ShortCircuit.pure_preserves, ``Rbs.ShortCircuit.effect_not_preserved,
                 ``Rbs.BlockRepeat.repeated_length, ``Rbs.BlockRepeat.one_agrees,
                 ``Rbs.BlockRepeat.two_values, ``Rbs.BlockRepeat.two_events,
                 ``Rbs.BlockRepeat.two_differs, ``Rbs.BlockRepeat.pure_preserves,
                 ``Rbs.BlockRepeat.drop_one_fails,
                 ``Rbs.NextSkip.skip_quiet, ``Rbs.NextSkip.run_effect,
                 ``Rbs.NextSkip.skip_hoist, ``Rbs.NextSkip.skip_differs,
                 ``Rbs.NextSkip.run_same, ``Rbs.NextSkip.pure_preserves,
                 ``Rbs.NextSkip.added_event_fails,
                 ``Rbs.TypeArguments.all_iff, ``Rbs.TypeArguments.read_prefix, ``Rbs.TypeArguments.arity_iff,
                 ``Rbs.TypeArgumentSpan.project_bounds, ``Rbs.TypeArgumentSpan.project_eq,
                 ``Rbs.TypeArgumentOwner.owns_iff, ``Rbs.TypeArgumentOwner.descendant_hidden,
                 ``Rbs.TypeArgumentOwner.unmatched, ``Rbs.TypeArgumentOwner.preserves_iff,
                 ``Rbs.TypeArgumentGuard.eligible_iff, ``Rbs.TypeArgumentGuard.hidden_interior,
                 ``Rbs.TypeArgumentGuard.boundary_eligible, ``Rbs.TypeArgumentGuard.independent_eligible,
                 ``Rbs.TypeArgumentPrecedence.interior_iff, ``Rbs.TypeArgumentPrecedence.outer_attached_iff,
                 ``Rbs.TypeArgumentPrecedence.outer_read_iff, ``Rbs.TypeArgumentPrecedence.attached_without_read_iff,
                 ``Rbs.TypeArgumentHeader.eligible_iff, ``Rbs.TypeArgumentHeader.whole_header,
                 ``Rbs.TypeArgumentHeader.other_line, ``Rbs.TypeArgumentHeader.commute,
                 ``Rbs.TypeArgumentRange.eligible_iff, ``Rbs.TypeArgumentRange.past_end,
                 ``Rbs.TypeArgumentRange.header_commute, ``Rbs.TypeArgumentRange.factory_commute,
                 ``Rbs.TypeArgumentPairs.no_difference_iff, ``Rbs.TypeArgumentPairs.preserved_iff,
                 ``Rbs.TypeArgumentPairs.difference_sound, ``Rbs.TypeArgumentPairs.common_order,
                 ``Rbs.TypeArgumentInventory.bijection_complete,
                 ``Rbs.TypeArgumentInventory.no_difference_iff,
                 ``Rbs.TypeArgumentInventory.preserved_iff,
                 ``Rbs.TypeArgumentInventory.dropped_call,
                 ``Rbs.TypeArgumentInventory.round_preserved,
                 ``Rbs.TypeArgumentInventory.dropped_pick,
                 ``Rbs.TypeArgumentInventory.reused_pick,
                 ``Rbs.TypeArgumentInventory.other_program,
                 ``Rbs.TypeArgumentInventory.crossed_identities,
                 ``Rbs.TypeArgumentRole.duplicate_method,
                 ``Rbs.TypeArgumentRole.method_name_drops_role,
                 ``Rbs.TypeArgumentRole.roles_preserved,
                 ``Rbs.TypeArgumentRole.method_name_only,
                 ``Rbs.TypeArgumentRole.copied_arguments,
                 ``Rbs.TypeArgumentPlace.duplicate_place,
                 ``Rbs.TypeArgumentPlace.one_site_drops,
                 ``Rbs.TypeArgumentPlace.places_preserved,
                 ``Rbs.TypeArgumentPlace.one_selector,
                 ``Rbs.TypeArgumentPlace.exchanged_arguments,
                 ``Rbs.TypeArgumentSpelling.different_slice,
                 ``Rbs.TypeArgumentSpelling.same_slice,
                 ``Rbs.TypeArgumentSpelling.pick_to_saved,
                 ``Rbs.TypeArgumentSpelling.pick_kept,
                 ``Rbs.TypeArgumentComment.stored_comment_as_return,
                 ``Rbs.TypeArgumentComment.stored_return_as_comment,
                 ``Rbs.TypeArgumentComment.comment_ne_reported,
                 ``Rbs.TypeArgumentComment.comment_stored_as_return,
                 ``Rbs.TypeArgumentComment.return_stored_as_comment,
                 ``Rbs.TypeArgumentComment.measured_kept,
                 ``Rbs.TypeArgumentArgument.stored_comment_as_argument,
                 ``Rbs.TypeArgumentArgument.stored_argument_as_comment,
                 ``Rbs.TypeArgumentArgument.comment_ne_argument,
                 ``Rbs.TypeArgumentArgument.comment_stored_as_argument,
                 ``Rbs.TypeArgumentArgument.argument_stored_as_comment,
                 ``Rbs.TypeArgumentArgument.measured_kept,
                 ``Rbs.TypeArgumentOccurrence.subst_absent,
                 ``Rbs.TypeArgumentOccurrence.map_subst_absent,
                 ``Rbs.TypeArgumentOccurrence.arguments_ignore_comment,
                 ``Rbs.TypeArgumentOccurrence.return_ignores_comment,
                 ``Rbs.TypeArgumentOccurrence.exchange_keeps_arguments,
                 ``Rbs.TypeArgumentOccurrence.exchange_keeps_return,
                 ``Rbs.TypeArgumentOccurrence.changed_argument,
                 ``Rbs.TypeArgumentOccurrence.changed_return,
                 ``Rbs.TypeArgumentOccurrence.printed_kept,
                 ``Rbs.TypeArgumentInstantiation.return_follows_comment,
                 ``Rbs.TypeArgumentInstantiation.argument_ignores_comment,
                 ``Rbs.TypeArgumentInstantiation.comments_split_return,
                 ``Rbs.TypeArgumentInstantiation.kept_other_return,
                 ``Rbs.TypeArgumentInstantiation.string_not_symbol,
                 ``Rbs.TypeArgumentInstantiation.symbol_not_string,
                 ``Rbs.ReturnExchange.colon_injective,
                 ``Rbs.ReturnExchange.exchange_moves,
                 ``Rbs.ReturnExchange.follows_string,
                 ``Rbs.ReturnExchange.follows_symbol,
                 ``Rbs.ReturnExchange.swapped_print,
                 ``Rbs.ReturnExchange.extract_keeps,
                 ``Rbs.ReturnExchange.exchange_keeps_runtime,
                 ``Rbs.ReturnExchange.exchange_moves_print,
                 ``Rbs.MismatchPlace.placed_on_call,
                 ``Rbs.MismatchPlace.marked_definition,
                 ``Rbs.MismatchPlace.distinct_place,
                 ``Rbs.MismatchPlace.role_first,
                 ``Rbs.MismatchPlace.different_lines,
                 ``Rbs.MismatchShift.one_step,
                 ``Rbs.MismatchShift.string_shifts,
                 ``Rbs.MismatchShift.symbol_shifts,
                 ``Rbs.MismatchShift.stale_string,
                 ``Rbs.MismatchShift.stale_line,
                 ``Rbs.MismatchShift.columns_stay,
                 ``Rbs.MismatchShift.line_moves,
                 ``Rbs.MismatchShift.call_moves,
                 ``Rbs.MismatchShift.role_first,
                 ``Rbs.MismatchGap.diagnostic_stays,
                 ``Rbs.MismatchGap.reading_a_move,
                 ``Rbs.MismatchGap.moved_line,
                 ``Rbs.MismatchGap.role_first,
                 ``Rbs.MismatchGap.call_moves,
                 ``Rbs.MismatchGap.not_the_call,
                 ``Rbs.TypeArgumentMismatch.declared_is_parameter,
                 ``Rbs.TypeArgumentMismatch.body_matches_symbol_return,
                 ``Rbs.TypeArgumentMismatch.body_is_not_string_return,
                 ``Rbs.TypeArgumentMismatch.one_message_two_returns,
                 ``Rbs.TypeArgumentMismatch.reading_body_as_return,
                 ``Rbs.TypeArgumentMismatch.string_call_is_not_the_body,
                 ``Rbs.TypeArgumentMismatch.symbol_call_matches_the_body,
                 ``Rbs.EditTransport.transport_preserves_bytes, ``Rbs.EditTransport.transport_rejects_crossing,
                 ``Rbs.ConstantLocation.direct_ignores_unrelated, ``Rbs.ConstantLocation.direct_transport_preserves_location,
                 ``Rbs.ConstantLocation.inherited_head_found, ``Rbs.ConstantLocation.inherited_skip_missing,
                 ``Rbs.ConstantLocation.no_ancestor_prepends_orders_agree, ``Rbs.ConstantLocation.ancestor_prepend_diverges,
                 ``Rbs.ConstantLocation.receiver_include_agrees,
                 ``Rbs.SiblingLine.changed_line,
                 ``Rbs.SiblingLine.move_shifts,
                 ``Rbs.SiblingLine.inline_shifts,
                 ``Rbs.SiblingLine.same_line,
                 ``Rbs.SiblingLine.move_delta,
                 ``Rbs.SiblingLine.inline_delta,
                 ``Rbs.MixinSuper.rename_preserves_chain,
                 ``Rbs.MixinSuper.later_include_precedes,
                 ``Rbs.MixinSuper.later_prepend_precedes,
                 ``Rbs.MixinSuper.no_superclass_method,
                 ``Rbs.MixinSuper.omitted_mixin_breaks_super,
                 ``Rbs.MixinSuper.two_include_value,
                 ``Rbs.MixinSuper.two_prepend_value,
                 ``Rbs.MapSpecialization.contract_iff, ``Rbs.MapSpecialization.same_result,
                 ``Rbs.MapSpecialization.different_block_argument,
                 ``Rbs.SorterVisibility.omit_iff, ``Rbs.SorterVisibility.modifier_iff,
                 ``Rbs.SorterVisibility.minimal_iff, ``Rbs.SorterVisibility.minimal_preserves,
                 ``Rbs.SorterVisibility.minimal_aliases,
                 ``Rbs.SorterVisibility.retain_iff, ``Rbs.SorterVisibility.corrected_compatible,
                 ``Rbs.SorterVisibility.compatible_iff, ``Rbs.SorterVisibility.aliases_preserved,
                 ``Rbs.SorterVisibility.private_iff, ``Rbs.SorterVisibility.observe_iff,
                 ``Rbs.SorterVisibility.preserved_iff, ``Rbs.SorterVisibility.method_control,
                 ``Rbs.SorterAliases.first_iff, ``Rbs.SorterAliases.fallback_iff,
                 ``Rbs.SorterAliases.classified, ``Rbs.SorterAliases.execute_iff,
                 ``Rbs.SorterAliases.initialized, ``Rbs.SorterAliases.without_fallback_iff,
                 ``Rbs.SorterBuckets.run_iff, ``Rbs.SorterBuckets.safe_iff,
                 ``Rbs.SorterBuckets.extend, ``Rbs.SorterBuckets.delivered,
                 ``Rbs.UpdatePair.bypass_iff, ``Rbs.UpdatePair.bypass_all_iff,
                 ``Rbs.KeywordReaders.reorder, ``Rbs.KeywordReaders.execute_sources,
                 ``Rbs.KeywordReaders.sources_iff, ``Rbs.KeywordReaders.counterexample, ``Rbs.KeywordReaders.reader_type,
                 ``Rbs.SwapSites.width, ``Rbs.SwapSites.scan_iff, ``Rbs.SwapSites.check_iff, ``Rbs.SwapSites.choices_iff,
                 ``Rbs.SwapSites.byte_width, ``Rbs.SwapSites.byte_split,
                 ``Rbs.SourcePosition.utf16_extra, ``Rbs.SourcePosition.decode_iff,
                 ``Rbs.LineEndings.raw_roundtrip, ``Rbs.LineEndings.lifts_iff, ``Rbs.LineEndings.lift_some,
                 ``Rbs.LineEndings.raw_byte_position, ``Rbs.LineEndings.normalized_slice,
                 ``Rbs.LineEndings.same_on_line, ``Rbs.LineEndings.lifted_one_line,
                 ``Rbs.ReaderSwap.preserves_iff, ``Rbs.ReaderSwap.concrete_iff,
                 ``Rbs.ReaderSwap.possible_iff, ``Rbs.ReaderSwap.ambiguous_iff, ``Rbs.ReaderSwap.possible_preserves_iff,
                 ``Rbs.ReaderSwap.universal_iff, ``Rbs.ReaderSwap.family_iff,
                 ``Rbs.GenericReader.instantiate_iff, ``Rbs.GenericReader.exists_iff, ``Rbs.GenericReader.interpret,
                 ``Rbs.PriceLookup.compile_valid, ``Rbs.PriceLookup.lookup_iff, ``Rbs.PriceLookup.routes_iff,
                 ``Rbs.PriceLookup.candidates_iff, ``Rbs.PriceLookup.covered,
                 ``Rbs.PriceLookup.declared_owner, ``Rbs.PriceLookup.route_at,
                 ``Rbs.GuardedReceiver.select_iff, ``Rbs.GuardedReceiver.dispatch_safe,
                 ``Rbs.GuardedReceiver.witness_none_iff, ``Rbs.GuardedReceiver.witness_valid,
                 ``Rbs.GuardedCopies.witness_none_iff, ``Rbs.GuardedCopies.witness_valid,
                 ``Rbs.Piecewise.select_same, ``Rbs.Piecewise.nil_iff, ``Rbs.Piecewise.nonnegative_iff,
                 ``Rbs.Piecewise.observations_iff, ``Rbs.Piecewise.witness_none_iff,
                 ``Rbs.Piecewise.witness_valid, ``Rbs.Piecewise.calls_iff,
                 ``Rbs.Piecewise.permitted, ``Rbs.Piecewise.consumer_iff,
                 ``Rbs.Arithmetic.substitute_correct, ``Rbs.Arithmetic.inlineLocal_correct,
                 ``Rbs.Arithmetic.extract_iff, ``Rbs.Arithmetic.inline_iff,
                 ``Rbs.Arithmetic.locals_iff, ``Rbs.Arithmetic.extract_witness,
                 ``Rbs.Arithmetic.irredundant,
                 ``Rbs.Arithmetic.positional, ``Rbs.Arithmetic.keyword, ``Rbs.Arithmetic.observations_iff,
                 ``Rbs.Arithmetic.witness_none_iff, ``Rbs.Arithmetic.witness_valid, ``Rbs.Arithmetic.admitted,
                 ``Rbs.Arithmetic.calls_iff, ``Rbs.Arithmetic.call_injective, ``Rbs.Arithmetic.agreement_iff,
                 ``Rbs.CallShape.calls_iff, ``Rbs.CallShape.sample_valid, ``Rbs.CallShape.spec_iff,
                 ``Rbs.CallShape.witness_none_iff, ``Rbs.CallShape.witness_valid, ``Rbs.CallShape.binding_iff,
                 ``Rbs.Binding.fill_iff, ``Rbs.Binding.bind_iff, ``Rbs.Binding.recover,
                 ``Rbs.Binding.preserved_iff, ``Rbs.Binding.changed_iff, ``Rbs.Binding.invalid_iff,
                 ``Rbs.Binding.same_arguments, ``Rbs.Binding.defaults_hide_iff,
                 ``Rbs.OriginEdit.preserved_iff, ``Rbs.OriginEdit.changed_iff,
                 ``Rbs.OriginEdit.unbound_iff, ``Rbs.OriginEdit.shared_inputs,
                 ``Rbs.StaticCall.choose_iff, ``Rbs.StaticCall.choose_none_iff,
                 ``Rbs.StaticCall.selected_at, ``Rbs.StaticCall.literal_selection,
                 ``Rbs.StaticCall.no_match_iff, ``Rbs.StaticCall.accepted_iff,
                 ``Rbs.StaticCall.rejected_witness, ``Rbs.StaticCall.widening_order,
                 ``Rbs.StaticCall.no_match_widened, ``Rbs.StaticEdit.fits_iff,
                 ``Rbs.StaticEdit.no_baseline_iff, ``Rbs.StaticEdit.lost_iff,
                 ``Rbs.StaticEdit.preserves_iff, ``Rbs.StaticEdit.rejected_witness,
                 ``Rbs.StaticEdit.distinguishing_consumer] do
    let some (.thmInfo _) := env.find? claim | throwError "Missing theorem {claim}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `Main || (`Rbs).isPrefixOf mod do continue
    for decl in data.constNames do
      let unexpected := (← collectAxioms decl).filter fun a => !allowed.contains a
      unless unexpected.isEmpty do
        logError m!"{mod}: {decl} depends on forbidden axioms {unexpected}"
    logInfo m!"{mod}: audited {data.constNames.size} declarations"
