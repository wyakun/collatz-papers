module

import Collatz

/-!
# Sparse — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.NearbyTotals.Room.backward
#print axioms Collatz.NearbyTotals.Room.backward
#check Collatz.NearbyTotals.Room.down
#print axioms Collatz.NearbyTotals.Room.down
#check Collatz.NearbyTotals.Room.forward
#print axioms Collatz.NearbyTotals.Room.forward
#check Collatz.NearbyTotals.Room.space
#print axioms Collatz.NearbyTotals.Room.space
#check Collatz.NearbyTotals.Room.up
#print axioms Collatz.NearbyTotals.Room.up
#check Collatz.NearbyTotals.by_total
#print axioms Collatz.NearbyTotals.by_total
#check Collatz.NearbyTotals.conditional
#print axioms Collatz.NearbyTotals.conditional
#check Collatz.NearbyTotals.crop_next
#print axioms Collatz.NearbyTotals.crop_next
#check Collatz.NearbyTotals.exp_neg_bound
#print axioms Collatz.NearbyTotals.exp_neg_bound
#check Collatz.NearbyTotals.exp_pair
#print axioms Collatz.NearbyTotals.exp_pair
#check Collatz.NearbyTotals.initial
#print axioms Collatz.NearbyTotals.initial
#check Collatz.NearbyTotals.linear
#print axioms Collatz.NearbyTotals.linear
#check Collatz.NearbyTotals.local_prefix
#print axioms Collatz.NearbyTotals.local_prefix
#check Collatz.NearbyTotals.local_suffix
#print axioms Collatz.NearbyTotals.local_suffix
#check Collatz.NearbyTotals.march
#print axioms Collatz.NearbyTotals.march
#check Collatz.NearbyTotals.matrix_nn
#print axioms Collatz.NearbyTotals.matrix_nn
#check Collatz.NearbyTotals.next_atom
#print axioms Collatz.NearbyTotals.next_atom
#check Collatz.NearbyTotals.rate_le
#print axioms Collatz.NearbyTotals.rate_le
#check Collatz.NearbyTotals.rate_pos
#print axioms Collatz.NearbyTotals.rate_pos
#check Collatz.NearbyTotals.ratio_identity
#print axioms Collatz.NearbyTotals.ratio_identity
#check Collatz.NearbyTotals.room
#print axioms Collatz.NearbyTotals.room
#check Collatz.NearbyTotals.score_ge
#print axioms Collatz.NearbyTotals.score_ge
#check Collatz.NearbyTotals.score_le
#print axioms Collatz.NearbyTotals.score_le
#check Collatz.NearbyTotals.score_of
#print axioms Collatz.NearbyTotals.score_of
#check Collatz.NearbyTotals.size_eq
#print axioms Collatz.NearbyTotals.size_eq
#check Collatz.NearbyTotals.size_pos
#print axioms Collatz.NearbyTotals.size_pos
#check Collatz.NearbyTotals.smooth_lower
#print axioms Collatz.NearbyTotals.smooth_lower
#check Collatz.NearbyTotals.smooth_upper
#print axioms Collatz.NearbyTotals.smooth_upper
#check Collatz.NearbyTotals.spaced
#print axioms Collatz.NearbyTotals.spaced
#check Collatz.NearbyTotals.spike_mean
#print axioms Collatz.NearbyTotals.spike_mean
#check Collatz.NearbyTotals.step
#print axioms Collatz.NearbyTotals.step
#check Collatz.NearbyTotals.test_prefix
#print axioms Collatz.NearbyTotals.test_prefix
#check Collatz.NearbyTotals.total_mean
#print axioms Collatz.NearbyTotals.total_mean
#check Collatz.NearbyTotals.walk
#print axioms Collatz.NearbyTotals.walk
#check Collatz.NearbyTotals.weak_ratio
#print axioms Collatz.NearbyTotals.weak_ratio
#check Collatz.Opening.Counted.rare
#print axioms Collatz.Opening.Counted.rare
#check Collatz.Opening.First.break_at
#print axioms Collatz.Opening.First.break_at
#check Collatz.Opening.First.cost
#print axioms Collatz.Opening.First.cost
#check Collatz.Opening.First.exceptional
#print axioms Collatz.Opening.First.exceptional
#check Collatz.Opening.First.fee_le
#print axioms Collatz.Opening.First.fee_le
#check Collatz.Opening.First.many
#print axioms Collatz.Opening.First.many
#check Collatz.Opening.First.one
#print axioms Collatz.Opening.First.one
#check Collatz.Opening.First.ordinary
#print axioms Collatz.Opening.First.ordinary
#check Collatz.Opening.First.seen
#print axioms Collatz.Opening.First.seen
#check Collatz.Opening.First.unconditional
#print axioms Collatz.Opening.First.unconditional
#check Collatz.Opening.First.unique
#print axioms Collatz.Opening.First.unique
#check Collatz.Opening.First.unseen
#print axioms Collatz.Opening.First.unseen
#check Collatz.Opening.First.visible
#print axioms Collatz.Opening.First.visible
#check Collatz.Opening.Miss.boundary
#print axioms Collatz.Opening.Miss.boundary
#check Collatz.Opening.Miss.dim
#print axioms Collatz.Opening.Miss.dim
#check Collatz.Opening.Miss.unique
#print axioms Collatz.Opening.Miss.unique
#check Collatz.Opening.Normal.paid
#print axioms Collatz.Opening.Normal.paid
#check Collatz.Opening.all_black
#print axioms Collatz.Opening.all_black
#check Collatz.Opening.binary_sum
#print axioms Collatz.Opening.binary_sum
#check Collatz.Opening.boost_eq
#print axioms Collatz.Opening.boost_eq
#check Collatz.Opening.boost_le
#print axioms Collatz.Opening.boost_le
#check Collatz.Opening.boost_pos
#print axioms Collatz.Opening.boost_pos
#check Collatz.Opening.change_mean
#print axioms Collatz.Opening.change_mean
#check Collatz.Opening.charge_diff
#print axioms Collatz.Opening.charge_diff
#check Collatz.Opening.charge_upper
#print axioms Collatz.Opening.charge_upper
#check Collatz.Opening.conditional
#print axioms Collatz.Opening.conditional
#check Collatz.Opening.credit_nn
#print axioms Collatz.Opening.credit_nn
#check Collatz.Opening.credit_paid
#print axioms Collatz.Opening.credit_paid
#check Collatz.Opening.credit_prefix
#print axioms Collatz.Opening.credit_prefix
#check Collatz.Opening.discount_bound
#print axioms Collatz.Opening.discount_bound
#check Collatz.Opening.discount_pos
#print axioms Collatz.Opening.discount_pos
#check Collatz.Opening.errors_nn
#print axioms Collatz.Opening.errors_nn
#check Collatz.Opening.errors_sum
#print axioms Collatz.Opening.errors_sum
#check Collatz.Opening.first_prefix
#print axioms Collatz.Opening.first_prefix
#check Collatz.Opening.first_price_sum
#print axioms Collatz.Opening.first_price_sum
#check Collatz.Opening.first_sum
#print axioms Collatz.Opening.first_sum
#check Collatz.Opening.generating_le
#print axioms Collatz.Opening.generating_le
#check Collatz.Opening.initial_nn
#print axioms Collatz.Opening.initial_nn
#check Collatz.Opening.initial_prefix
#print axioms Collatz.Opening.initial_prefix
#check Collatz.Opening.intermediate
#print axioms Collatz.Opening.intermediate
#check Collatz.Opening.inverse_rate
#print axioms Collatz.Opening.inverse_rate
#check Collatz.Opening.long_run
#print axioms Collatz.Opening.long_run
#check Collatz.Opening.loss_le
#print axioms Collatz.Opening.loss_le
#check Collatz.Opening.loss_nn
#print axioms Collatz.Opening.loss_nn
#check Collatz.Opening.loss_zero
#print axioms Collatz.Opening.loss_zero
#check Collatz.Opening.no_bill
#print axioms Collatz.Opening.no_bill
#check Collatz.Opening.number_cut
#print axioms Collatz.Opening.number_cut
#check Collatz.Opening.penalty_cut
#print axioms Collatz.Opening.penalty_cut
#check Collatz.Opening.penalty_restart
#print axioms Collatz.Opening.penalty_restart
#check Collatz.Opening.potential_add
#print axioms Collatz.Opening.potential_add
#check Collatz.Opening.potential_split
#print axioms Collatz.Opening.potential_split
#check Collatz.Opening.potential_step
#print axioms Collatz.Opening.potential_step
#check Collatz.Opening.prefix_mean
#print axioms Collatz.Opening.prefix_mean
#check Collatz.Opening.product
#print axioms Collatz.Opening.product
#check Collatz.Opening.rare_after
#print axioms Collatz.Opening.rare_after
#check Collatz.Opening.real_cost_le
#print axioms Collatz.Opening.real_cost_le
#check Collatz.Opening.real_nn
#print axioms Collatz.Opening.real_nn
#check Collatz.Opening.real_sum
#print axioms Collatz.Opening.real_sum
#check Collatz.Opening.remainder
#print axioms Collatz.Opening.remainder
#check Collatz.Opening.scale_pos
#print axioms Collatz.Opening.scale_pos
#check Collatz.Opening.score_change
#print axioms Collatz.Opening.score_change
#check Collatz.Opening.score_mono
#print axioms Collatz.Opening.score_mono
#check Collatz.Opening.score_zero
#print axioms Collatz.Opening.score_zero
#check Collatz.Opening.segment_add
#print axioms Collatz.Opening.segment_add
#check Collatz.Opening.short_words
#print axioms Collatz.Opening.short_words
#check Collatz.Opening.slope_le
#print axioms Collatz.Opening.slope_le
#check Collatz.Opening.slope_pos
#print axioms Collatz.Opening.slope_pos
#check Collatz.Opening.stop_le
#print axioms Collatz.Opening.stop_le
#check Collatz.Opening.stop_lt
#print axioms Collatz.Opening.stop_lt
#check Collatz.Opening.units_pos
#print axioms Collatz.Opening.units_pos
#check Collatz.Opening.upper
#print axioms Collatz.Opening.upper
#check Collatz.Sliding.Rare.far
#print axioms Collatz.Sliding.Rare.far
#check Collatz.Sliding.Rare.fits
#print axioms Collatz.Sliding.Rare.fits
#check Collatz.Sliding.Rare.hit
#print axioms Collatz.Sliding.Rare.hit
#check Collatz.Sliding.average_eq
#print axioms Collatz.Sliding.average_eq
#check Collatz.Sliding.before_size
#print axioms Collatz.Sliding.before_size
#check Collatz.Sliding.choices_iff
#print axioms Collatz.Sliding.choices_iff
#check Collatz.Sliding.cover
#print axioms Collatz.Sliding.cover
#check Collatz.Sliding.disjoint
#print axioms Collatz.Sliding.disjoint
#check Collatz.Sliding.events_iff
#print axioms Collatz.Sliding.events_iff
#check Collatz.Sliding.geometric_eq
#print axioms Collatz.Sliding.geometric_eq
#check Collatz.Sliding.geometric_size
#print axioms Collatz.Sliding.geometric_size
#check Collatz.Sliding.individual
#print axioms Collatz.Sliding.individual
#check Collatz.Sliding.jensen
#print axioms Collatz.Sliding.jensen
#check Collatz.Sliding.mix
#print axioms Collatz.Sliding.mix
#check Collatz.Sliding.number_eq
#print axioms Collatz.Sliding.number_eq
#check Collatz.Sliding.number_nn
#print axioms Collatz.Sliding.number_nn
#check Collatz.Sliding.part_agree
#print axioms Collatz.Sliding.part_agree
#check Collatz.Sliding.part_ones
#print axioms Collatz.Sliding.part_ones
#check Collatz.Sliding.part_seen
#print axioms Collatz.Sliding.part_seen
#check Collatz.Sliding.part_white
#print axioms Collatz.Sliding.part_white
#check Collatz.Sliding.penalty_nn
#print axioms Collatz.Sliding.penalty_nn
#check Collatz.Sliding.rate_sum
#print axioms Collatz.Sliding.rate_sum
#check Collatz.Sliding.scales_iff
#print axioms Collatz.Sliding.scales_iff
#check Collatz.Sliding.scales_price
#print axioms Collatz.Sliding.scales_price
#check Collatz.Sliding.small_product
#print axioms Collatz.Sliding.small_product
#check Collatz.Sliding.starts_iff
#print axioms Collatz.Sliding.starts_iff
#check Collatz.Sliding.targets
#print axioms Collatz.Sliding.targets
#check Collatz.Sliding.testing_card
#print axioms Collatz.Sliding.testing_card
#check Collatz.Sliding.testing_iff
#print axioms Collatz.Sliding.testing_iff
#check Collatz.Sliding.untwist
#print axioms Collatz.Sliding.untwist
#check Collatz.Sliding.visibility
#print axioms Collatz.Sliding.visibility
#check Collatz.Sliding.weight_bound
#print axioms Collatz.Sliding.weight_bound
#check Collatz.Sliding.weight_pos
#print axioms Collatz.Sliding.weight_pos
#check Collatz.Sliding.whites_eq
#print axioms Collatz.Sliding.whites_eq
#check Collatz.Sliding.windows
#print axioms Collatz.Sliding.windows
#check Collatz.Sliding.witness
#print axioms Collatz.Sliding.witness
#check Collatz.SparseBlocks.Active.rare
#print axioms Collatz.SparseBlocks.Active.rare
#check Collatz.SparseBlocks.Active.small
#print axioms Collatz.SparseBlocks.Active.small
#check Collatz.SparseBlocks.Dark.down
#print axioms Collatz.SparseBlocks.Dark.down
#check Collatz.SparseBlocks.Dark.exit
#print axioms Collatz.SparseBlocks.Dark.exit
#check Collatz.SparseBlocks.Dark.formula
#print axioms Collatz.SparseBlocks.Dark.formula
#check Collatz.SparseBlocks.Dark.modulus
#print axioms Collatz.SparseBlocks.Dark.modulus
#check Collatz.SparseBlocks.Dark.no_exit
#print axioms Collatz.SparseBlocks.Dark.no_exit
#check Collatz.SparseBlocks.Dark.pos
#print axioms Collatz.SparseBlocks.Dark.pos
#check Collatz.SparseBlocks.Dark.shrink
#print axioms Collatz.SparseBlocks.Dark.shrink
#check Collatz.SparseBlocks.Dark.small
#print axioms Collatz.SparseBlocks.Dark.small
#check Collatz.SparseBlocks.Dark.step
#print axioms Collatz.SparseBlocks.Dark.step
#check Collatz.SparseBlocks.Dark.vanish
#print axioms Collatz.SparseBlocks.Dark.vanish
#check Collatz.SparseBlocks.Trigger.force
#print axioms Collatz.SparseBlocks.Trigger.force
#check Collatz.SparseBlocks.Trigger.tiny
#print axioms Collatz.SparseBlocks.Trigger.tiny
#check Collatz.SparseBlocks.Trigger.unit
#print axioms Collatz.SparseBlocks.Trigger.unit
#check Collatz.SparseBlocks.active_of_short
#print axioms Collatz.SparseBlocks.active_of_short
#check Collatz.SparseBlocks.after_bound
#print axioms Collatz.SparseBlocks.after_bound
#check Collatz.SparseBlocks.after_mod
#print axioms Collatz.SparseBlocks.after_mod
#check Collatz.SparseBlocks.black_bound
#print axioms Collatz.SparseBlocks.black_bound
#check Collatz.SparseBlocks.decay
#print axioms Collatz.SparseBlocks.decay
#check Collatz.SparseBlocks.full
#print axioms Collatz.SparseBlocks.full
#check Collatz.SparseBlocks.horizon
#print axioms Collatz.SparseBlocks.horizon
#check Collatz.SparseBlocks.index_bound
#print axioms Collatz.SparseBlocks.index_bound
#check Collatz.SparseBlocks.index_power
#print axioms Collatz.SparseBlocks.index_power
#check Collatz.SparseBlocks.length_le
#print axioms Collatz.SparseBlocks.length_le
#check Collatz.SparseBlocks.mod_eq
#print axioms Collatz.SparseBlocks.mod_eq
#check Collatz.SparseBlocks.one_period
#print axioms Collatz.SparseBlocks.one_period
#check Collatz.SparseBlocks.period_length
#print axioms Collatz.SparseBlocks.period_length
#check Collatz.SparseBlocks.period_min
#print axioms Collatz.SparseBlocks.period_min
#check Collatz.SparseBlocks.period_pos
#print axioms Collatz.SparseBlocks.period_pos
#check Collatz.SparseBlocks.period_real
#print axioms Collatz.SparseBlocks.period_real
#check Collatz.SparseBlocks.price_bound
#print axioms Collatz.SparseBlocks.price_bound
#check Collatz.SparseBlocks.same_mod
#print axioms Collatz.SparseBlocks.same_mod
#check Collatz.SparseBlocks.span_pos
#print axioms Collatz.SparseBlocks.span_pos
#check Collatz.SparseBlocks.tail_large
#print axioms Collatz.SparseBlocks.tail_large
#check Collatz.SparseBlocks.tail_le
#print axioms Collatz.SparseBlocks.tail_le
#check Collatz.SparseBlocks.tail_pos
#print axioms Collatz.SparseBlocks.tail_pos
#check Collatz.SparseBlocks.test_fail
#print axioms Collatz.SparseBlocks.test_fail
#check Collatz.SparseBlocks.test_white
#print axioms Collatz.SparseBlocks.test_white
#check Collatz.SparseBlocks.three_periods
#print axioms Collatz.SparseBlocks.three_periods
#check Collatz.SparseMoment.amount_pos
#print axioms Collatz.SparseMoment.amount_pos
#check Collatz.SparseMoment.discounted_le
#print axioms Collatz.SparseMoment.discounted_le
#check Collatz.SparseMoment.q_bound
#print axioms Collatz.SparseMoment.q_bound
#check Collatz.SparseMoment.q_le
#print axioms Collatz.SparseMoment.q_le
#check Collatz.SparseMoment.q_pos
#print axioms Collatz.SparseMoment.q_pos
#check Collatz.SparseMoment.r_pos
#print axioms Collatz.SparseMoment.r_pos
#check Collatz.SparseMoment.s_pos
#print axioms Collatz.SparseMoment.s_pos
