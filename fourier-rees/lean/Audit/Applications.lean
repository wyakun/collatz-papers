module

import Collatz

/-!
# Applications — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.Continuation.Lists
#print axioms Collatz.Continuation.Lists
#check Collatz.Continuation.Source
#print axioms Collatz.Continuation.Source
#check Collatz.Continuation.Source.Accurate
#print axioms Collatz.Continuation.Source.Accurate
#check Collatz.Continuation.Source.at_most_one
#print axioms Collatz.Continuation.Source.at_most_one
#check Collatz.Continuation.Source.at_time
#print axioms Collatz.Continuation.Source.at_time
#check Collatz.Continuation.Source.complement
#print axioms Collatz.Continuation.Source.complement
#check Collatz.Continuation.Source.congr
#print axioms Collatz.Continuation.Source.congr
#check Collatz.Continuation.Source.empty
#print axioms Collatz.Continuation.Source.empty
#check Collatz.Continuation.Source.event
#print axioms Collatz.Continuation.Source.event
#check Collatz.Continuation.Source.inclusion
#print axioms Collatz.Continuation.Source.inclusion
#check Collatz.Continuation.Source.lower
#print axioms Collatz.Continuation.Source.lower
#check Collatz.Continuation.Source.mono
#print axioms Collatz.Continuation.Source.mono
#check Collatz.Continuation.Source.nonneg
#print axioms Collatz.Continuation.Source.nonneg
#check Collatz.Continuation.Source.or_le
#print axioms Collatz.Continuation.Source.or_le
#check Collatz.Continuation.Source.partition
#print axioms Collatz.Continuation.Source.partition
#check Collatz.Continuation.Source.pr
#print axioms Collatz.Continuation.Source.pr
#check Collatz.Continuation.Source.sets
#print axioms Collatz.Continuation.Source.sets
#check Collatz.Continuation.Source.too_fast
#print axioms Collatz.Continuation.Source.too_fast
#check Collatz.Continuation.Source.too_small
#print axioms Collatz.Continuation.Source.too_small
#check Collatz.Continuation.Source.total
#print axioms Collatz.Continuation.Source.total
#check Collatz.Continuation.Source.union
#print axioms Collatz.Continuation.Source.union
#check Collatz.Continuation.after
#print axioms Collatz.Continuation.after
#check Collatz.Continuation.duration
#print axioms Collatz.Continuation.duration
#check Collatz.Continuation.duration_eq
#print axioms Collatz.Continuation.duration_eq
#check Collatz.Continuation.exponent_pos
#print axioms Collatz.Continuation.exponent_pos
#check Collatz.Continuation.fair
#print axioms Collatz.Continuation.fair
#check Collatz.Continuation.from_classes
#print axioms Collatz.Continuation.from_classes
#check Collatz.Continuation.future
#print axioms Collatz.Continuation.future
#check Collatz.Continuation.future_iff
#print axioms Collatz.Continuation.future_iff
#check Collatz.Continuation.high
#print axioms Collatz.Continuation.high
#check Collatz.Continuation.ideal
#print axioms Collatz.Continuation.ideal
#check Collatz.Continuation.ideal_complement
#print axioms Collatz.Continuation.ideal_complement
#check Collatz.Continuation.ideal_sum
#print axioms Collatz.Continuation.ideal_sum
#check Collatz.Continuation.main_term
#print axioms Collatz.Continuation.main_term
#check Collatz.Continuation.mem_short
#print axioms Collatz.Continuation.mem_short
#check Collatz.Continuation.model
#print axioms Collatz.Continuation.model
#check Collatz.Continuation.model_nn
#print axioms Collatz.Continuation.model_nn
#check Collatz.Continuation.model_part
#print axioms Collatz.Continuation.model_part
#check Collatz.Continuation.model_sum
#print axioms Collatz.Continuation.model_sum
#check Collatz.Continuation.offset_term
#print axioms Collatz.Continuation.offset_term
#check Collatz.Continuation.short
#print axioms Collatz.Continuation.short
#check Collatz.Continuation.start_zero
#print axioms Collatz.Continuation.start_zero
#check Collatz.Continuation.truncate
#print axioms Collatz.Continuation.truncate
#check Collatz.IntegerWindow.add_slices
#print axioms Collatz.IntegerWindow.add_slices
#check Collatz.IntegerWindow.along
#print axioms Collatz.IntegerWindow.along
#check Collatz.IntegerWindow.available_word
#print axioms Collatz.IntegerWindow.available_word
#check Collatz.IntegerWindow.before
#print axioms Collatz.IntegerWindow.before
#check Collatz.IntegerWindow.before_fits
#print axioms Collatz.IntegerWindow.before_fits
#check Collatz.IntegerWindow.before_nonnegative
#print axioms Collatz.IntegerWindow.before_nonnegative
#check Collatz.IntegerWindow.block_mod
#print axioms Collatz.IntegerWindow.block_mod
#check Collatz.IntegerWindow.boundary
#print axioms Collatz.IntegerWindow.boundary
#check Collatz.IntegerWindow.choice_iff
#print axioms Collatz.IntegerWindow.choice_iff
#check Collatz.IntegerWindow.choices
#print axioms Collatz.IntegerWindow.choices
#check Collatz.IntegerWindow.clip
#print axioms Collatz.IntegerWindow.clip
#check Collatz.IntegerWindow.clip_eq
#print axioms Collatz.IntegerWindow.clip_eq
#check Collatz.IntegerWindow.clip_le
#print axioms Collatz.IntegerWindow.clip_le
#check Collatz.IntegerWindow.clip_nn
#print axioms Collatz.IntegerWindow.clip_nn
#check Collatz.IntegerWindow.clip_sum
#print axioms Collatz.IntegerWindow.clip_sum
#check Collatz.IntegerWindow.congr_lifts
#print axioms Collatz.IntegerWindow.congr_lifts
#check Collatz.IntegerWindow.dates
#print axioms Collatz.IntegerWindow.dates
#check Collatz.IntegerWindow.dates_card
#print axioms Collatz.IntegerWindow.dates_card
#check Collatz.IntegerWindow.dates_iff
#print axioms Collatz.IntegerWindow.dates_iff
#check Collatz.IntegerWindow.earlier
#print axioms Collatz.IntegerWindow.earlier
#check Collatz.IntegerWindow.edge
#print axioms Collatz.IntegerWindow.edge
#check Collatz.IntegerWindow.expected
#print axioms Collatz.IntegerWindow.expected
#check Collatz.IntegerWindow.forward_odd_count
#print axioms Collatz.IntegerWindow.forward_odd_count
#check Collatz.IntegerWindow.fraction
#print axioms Collatz.IntegerWindow.fraction
#check Collatz.IntegerWindow.framed
#print axioms Collatz.IntegerWindow.framed
#check Collatz.IntegerWindow.framedExpected
#print axioms Collatz.IntegerWindow.framedExpected
#check Collatz.IntegerWindow.freeFramedExpected
#print axioms Collatz.IntegerWindow.freeFramedExpected
#check Collatz.IntegerWindow.fullExpected
#print axioms Collatz.IntegerWindow.fullExpected
#check Collatz.IntegerWindow.identify
#print axioms Collatz.IntegerWindow.identify
#check Collatz.IntegerWindow.image_lt
#print axioms Collatz.IntegerWindow.image_lt
#check Collatz.IntegerWindow.lift
#print axioms Collatz.IntegerWindow.lift
#check Collatz.IntegerWindow.lift_data
#print axioms Collatz.IntegerWindow.lift_data
#check Collatz.IntegerWindow.lifted_interval
#print axioms Collatz.IntegerWindow.lifted_interval
#check Collatz.IntegerWindow.lifted_ratio
#print axioms Collatz.IntegerWindow.lifted_ratio
#check Collatz.IntegerWindow.localTest
#print axioms Collatz.IntegerWindow.localTest
#check Collatz.IntegerWindow.mem_starts
#print axioms Collatz.IntegerWindow.mem_starts
#check Collatz.IntegerWindow.mem_tiles
#print axioms Collatz.IntegerWindow.mem_tiles
#check Collatz.IntegerWindow.mem_unrestricted
#print axioms Collatz.IntegerWindow.mem_unrestricted
#check Collatz.IntegerWindow.next_class
#print axioms Collatz.IntegerWindow.next_class
#check Collatz.IntegerWindow.odd_image_class
#print axioms Collatz.IntegerWindow.odd_image_class
#check Collatz.IntegerWindow.odd_preimage
#print axioms Collatz.IntegerWindow.odd_preimage
#check Collatz.IntegerWindow.output_lt
#print axioms Collatz.IntegerWindow.output_lt
#check Collatz.IntegerWindow.pieces
#print axioms Collatz.IntegerWindow.pieces
#check Collatz.IntegerWindow.preserve_interval
#print axioms Collatz.IntegerWindow.preserve_interval
#check Collatz.IntegerWindow.relative
#print axioms Collatz.IntegerWindow.relative
#check Collatz.IntegerWindow.rescale
#print axioms Collatz.IntegerWindow.rescale
#check Collatz.IntegerWindow.same_input
#print axioms Collatz.IntegerWindow.same_input
#check Collatz.IntegerWindow.scale_frame
#print axioms Collatz.IntegerWindow.scale_frame
#check Collatz.IntegerWindow.segment
#print axioms Collatz.IntegerWindow.segment
#check Collatz.IntegerWindow.segment_iff
#print axioms Collatz.IntegerWindow.segment_iff
#check Collatz.IntegerWindow.span
#print axioms Collatz.IntegerWindow.span
#check Collatz.IntegerWindow.span_nn
#print axioms Collatz.IntegerWindow.span_nn
#check Collatz.IntegerWindow.span_sum
#print axioms Collatz.IntegerWindow.span_sum
#check Collatz.IntegerWindow.sum_three
#print axioms Collatz.IntegerWindow.sum_three
#check Collatz.IntegerWindow.three_radius
#print axioms Collatz.IntegerWindow.three_radius
#check Collatz.IntegerWindow.tiles
#print axioms Collatz.IntegerWindow.tiles
#check Collatz.IntegerWindow.translate_to_odd
#print axioms Collatz.IntegerWindow.translate_to_odd
#check Collatz.IntegerWindow.words_size
#print axioms Collatz.IntegerWindow.words_size
