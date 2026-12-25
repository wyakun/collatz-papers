module

import Collatz

/-!
# Exchange — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.Conditioning.adjacent
#print axioms Collatz.Conditioning.adjacent
#check Collatz.Conditioning.advance
#print axioms Collatz.Conditioning.advance
#check Collatz.Conditioning.at_mean
#print axioms Collatz.Conditioning.at_mean
#check Collatz.Conditioning.atom_comparison
#print axioms Collatz.Conditioning.atom_comparison
#check Collatz.Conditioning.comparison
#print axioms Collatz.Conditioning.comparison
#check Collatz.Conditioning.conditional
#print axioms Collatz.Conditioning.conditional
#check Collatz.Conditioning.count_reorder
#print axioms Collatz.Conditioning.count_reorder
#check Collatz.Conditioning.factor_pos
#print axioms Collatz.Conditioning.factor_pos
#check Collatz.Conditioning.fixed_one
#print axioms Collatz.Conditioning.fixed_one
#check Collatz.Conditioning.fixed_reorder
#print axioms Collatz.Conditioning.fixed_reorder
#check Collatz.Conditioning.gate_compact
#print axioms Collatz.Conditioning.gate_compact
#check Collatz.Conditioning.gate_sparse
#print axioms Collatz.Conditioning.gate_sparse
#check Collatz.Conditioning.hill_left
#print axioms Collatz.Conditioning.hill_left
#check Collatz.Conditioning.hill_right
#print axioms Collatz.Conditioning.hill_right
#check Collatz.Conditioning.one_more
#print axioms Collatz.Conditioning.one_more
#check Collatz.Conditioning.pair_law
#print axioms Collatz.Conditioning.pair_law
#check Collatz.Conditioning.prefix_bound
#print axioms Collatz.Conditioning.prefix_bound
#check Collatz.Conditioning.prefix_fraction
#print axioms Collatz.Conditioning.prefix_fraction
#check Collatz.Conditioning.ratio_bound
#print axioms Collatz.Conditioning.ratio_bound
#check Collatz.Conditioning.same_successes
#print axioms Collatz.Conditioning.same_successes
#check Collatz.Conditioning.segment
#print axioms Collatz.Conditioning.segment
#check Collatz.Conditioning.shorten
#print axioms Collatz.Conditioning.shorten
#check Collatz.Conditioning.tilted_add
#print axioms Collatz.Conditioning.tilted_add
#check Collatz.Exchange.AllRows.bound
#print axioms Collatz.Exchange.AllRows.bound
#check Collatz.Exchange.BlockLaw.Near
#print axioms Collatz.Exchange.BlockLaw.Near
#check Collatz.Exchange.BlockLaw.Windows
#print axioms Collatz.Exchange.BlockLaw.Windows
#check Collatz.Exchange.BlockLaw.average_budget
#print axioms Collatz.Exchange.BlockLaw.average_budget
#check Collatz.Exchange.BlockLaw.budget
#print axioms Collatz.Exchange.BlockLaw.budget
#check Collatz.Exchange.BlockLaw.per_cell
#print axioms Collatz.Exchange.BlockLaw.per_cell
#check Collatz.Exchange.BlockLaw.squared_budget
#print axioms Collatz.Exchange.BlockLaw.squared_budget
#check Collatz.Exchange.Cut.inj
#print axioms Collatz.Exchange.Cut.inj
#check Collatz.Exchange.LargeShifts.Good
#print axioms Collatz.Exchange.LargeShifts.Good
#check Collatz.Exchange.LargeShifts.smaller
#print axioms Collatz.Exchange.LargeShifts.smaller
#check Collatz.Exchange.MomentBound.mono
#print axioms Collatz.Exchange.MomentBound.mono
#check Collatz.Exchange.Range.budget
#print axioms Collatz.Exchange.Range.budget
#check Collatz.Exchange.Range.heights
#print axioms Collatz.Exchange.Range.heights
#check Collatz.Exchange.Range.large
#print axioms Collatz.Exchange.Range.large
#check Collatz.Exchange.Range.width_le
#print axioms Collatz.Exchange.Range.width_le
#check Collatz.Exchange.Row.at_most
#print axioms Collatz.Exchange.Row.at_most
#check Collatz.Exchange.Row.budget
#print axioms Collatz.Exchange.Row.budget
#check Collatz.Exchange.Row.enough
#print axioms Collatz.Exchange.Row.enough
#check Collatz.Exchange.Row.mean_le
#print axioms Collatz.Exchange.Row.mean_le
#check Collatz.Exchange.Row.twice
#print axioms Collatz.Exchange.Row.twice
#check Collatz.Exchange.Spaced.initial
#print axioms Collatz.Exchange.Spaced.initial
#check Collatz.Exchange.actual_hits
#print axioms Collatz.Exchange.actual_hits
#check Collatz.Exchange.adequate
#print axioms Collatz.Exchange.adequate
#check Collatz.Exchange.alarm_bad
#print axioms Collatz.Exchange.alarm_bad
#check Collatz.Exchange.alarm_mean
#print axioms Collatz.Exchange.alarm_mean
#check Collatz.Exchange.alarm_nn
#print axioms Collatz.Exchange.alarm_nn
#check Collatz.Exchange.alerts_bad
#print axioms Collatz.Exchange.alerts_bad
#check Collatz.Exchange.alerts_nn
#print axioms Collatz.Exchange.alerts_nn
#check Collatz.Exchange.away_center
#print axioms Collatz.Exchange.away_center
#check Collatz.Exchange.away_period
#print axioms Collatz.Exchange.away_period
#check Collatz.Exchange.card_upper
#print axioms Collatz.Exchange.card_upper
#check Collatz.Exchange.centered_exp
#print axioms Collatz.Exchange.centered_exp
#check Collatz.Exchange.coefficient_pos
#print axioms Collatz.Exchange.coefficient_pos
#check Collatz.Exchange.compact_height
#print axioms Collatz.Exchange.compact_height
#check Collatz.Exchange.compact_length
#print axioms Collatz.Exchange.compact_length
#check Collatz.Exchange.compact_paid
#print axioms Collatz.Exchange.compact_paid
#check Collatz.Exchange.compact_separation
#print axioms Collatz.Exchange.compact_separation
#check Collatz.Exchange.copies_fit
#print axioms Collatz.Exchange.copies_fit
#check Collatz.Exchange.copies_lower
#print axioms Collatz.Exchange.copies_lower
#check Collatz.Exchange.copies_pos
#print axioms Collatz.Exchange.copies_pos
#check Collatz.Exchange.copies_upper
#print axioms Collatz.Exchange.copies_upper
#check Collatz.Exchange.count_bound
#print axioms Collatz.Exchange.count_bound
#check Collatz.Exchange.decay
#print axioms Collatz.Exchange.decay
#check Collatz.Exchange.decision_prefix
#print axioms Collatz.Exchange.decision_prefix
#check Collatz.Exchange.depth_inc
#print axioms Collatz.Exchange.depth_inc
#check Collatz.Exchange.disjoint
#print axioms Collatz.Exchange.disjoint
#check Collatz.Exchange.envelope_nn
#print axioms Collatz.Exchange.envelope_nn
#check Collatz.Exchange.eventually_long
#print axioms Collatz.Exchange.eventually_long
#check Collatz.Exchange.exp_upper
#print axioms Collatz.Exchange.exp_upper
#check Collatz.Exchange.exponential
#print axioms Collatz.Exchange.exponential
#check Collatz.Exchange.factor
#print axioms Collatz.Exchange.factor
#check Collatz.Exchange.fits_steps
#print axioms Collatz.Exchange.fits_steps
#check Collatz.Exchange.gain
#print axioms Collatz.Exchange.gain
#check Collatz.Exchange.generating
#print axioms Collatz.Exchange.generating
#check Collatz.Exchange.growth
#print axioms Collatz.Exchange.growth
#check Collatz.Exchange.height_dec
#print axioms Collatz.Exchange.height_dec
#check Collatz.Exchange.height_step
#print axioms Collatz.Exchange.height_step
#check Collatz.Exchange.hit_eq
#print axioms Collatz.Exchange.hit_eq
#check Collatz.Exchange.hit_prefix
#print axioms Collatz.Exchange.hit_prefix
#check Collatz.Exchange.hits_eq
#print axioms Collatz.Exchange.hits_eq
#check Collatz.Exchange.index_eq
#print axioms Collatz.Exchange.index_eq
#check Collatz.Exchange.integer_lift
#print axioms Collatz.Exchange.integer_lift
#check Collatz.Exchange.internal
#print axioms Collatz.Exchange.internal
#check Collatz.Exchange.interval_price
#print axioms Collatz.Exchange.interval_price
#check Collatz.Exchange.inverse_part
#print axioms Collatz.Exchange.inverse_part
#check Collatz.Exchange.iterate
#print axioms Collatz.Exchange.iterate
#check Collatz.Exchange.large_order
#print axioms Collatz.Exchange.large_order
#check Collatz.Exchange.length_cost
#print axioms Collatz.Exchange.length_cost
#check Collatz.Exchange.length_lower
#print axioms Collatz.Exchange.length_lower
#check Collatz.Exchange.length_paid
#print axioms Collatz.Exchange.length_paid
#check Collatz.Exchange.length_upper
#print axioms Collatz.Exchange.length_upper
#check Collatz.Exchange.level_drop
#print axioms Collatz.Exchange.level_drop
#check Collatz.Exchange.level_floor
#print axioms Collatz.Exchange.level_floor
#check Collatz.Exchange.level_size
#print axioms Collatz.Exchange.level_size
#check Collatz.Exchange.limits
#print axioms Collatz.Exchange.limits
#check Collatz.Exchange.lossRate_pos
#print axioms Collatz.Exchange.lossRate_pos
#check Collatz.Exchange.lower_modulus
#print axioms Collatz.Exchange.lower_modulus
#check Collatz.Exchange.margin_pos
#print axioms Collatz.Exchange.margin_pos
#check Collatz.Exchange.margin_small
#print axioms Collatz.Exchange.margin_small
#check Collatz.Exchange.mean_le
#print axioms Collatz.Exchange.mean_le
#check Collatz.Exchange.mixed_last
#print axioms Collatz.Exchange.mixed_last
#check Collatz.Exchange.mixed_part
#print axioms Collatz.Exchange.mixed_part
#check Collatz.Exchange.mixed_prefix
#print axioms Collatz.Exchange.mixed_prefix
#check Collatz.Exchange.mixed_white
#print axioms Collatz.Exchange.mixed_white
#check Collatz.Exchange.narrow_band
#print axioms Collatz.Exchange.narrow_band
#check Collatz.Exchange.ones_mono
#print axioms Collatz.Exchange.ones_mono
#check Collatz.Exchange.paired
#print axioms Collatz.Exchange.paired
#check Collatz.Exchange.part_count
#print axioms Collatz.Exchange.part_count
#check Collatz.Exchange.pieces
#print axioms Collatz.Exchange.pieces
#check Collatz.Exchange.positive_eq
#print axioms Collatz.Exchange.positive_eq
#check Collatz.Exchange.price_bound
#print axioms Collatz.Exchange.price_bound
#check Collatz.Exchange.price_factor
#print axioms Collatz.Exchange.price_factor
#check Collatz.Exchange.productWeight_nn
#print axioms Collatz.Exchange.productWeight_nn
#check Collatz.Exchange.product_left
#print axioms Collatz.Exchange.product_left
#check Collatz.Exchange.quiet_part
#print axioms Collatz.Exchange.quiet_part
#check Collatz.Exchange.rank_part
#print axioms Collatz.Exchange.rank_part
#check Collatz.Exchange.rare
#print axioms Collatz.Exchange.rare
#check Collatz.Exchange.real_lift
#print axioms Collatz.Exchange.real_lift
#check Collatz.Exchange.recover
#print axioms Collatz.Exchange.recover
#check Collatz.Exchange.rees
#print axioms Collatz.Exchange.rees
#check Collatz.Exchange.remove_last
#print axioms Collatz.Exchange.remove_last
#check Collatz.Exchange.segmentWeight_left
#print axioms Collatz.Exchange.segmentWeight_left
#check Collatz.Exchange.segmentWeight_next
#print axioms Collatz.Exchange.segmentWeight_next
#check Collatz.Exchange.segment_bound
#print axioms Collatz.Exchange.segment_bound
#check Collatz.Exchange.separated_slots
#print axioms Collatz.Exchange.separated_slots
#check Collatz.Exchange.short
#print axioms Collatz.Exchange.short
#check Collatz.Exchange.slot_bounds
#print axioms Collatz.Exchange.slot_bounds
#check Collatz.Exchange.start_piece
#print axioms Collatz.Exchange.start_piece
#check Collatz.Exchange.states_nonempty
#print axioms Collatz.Exchange.states_nonempty
#check Collatz.Exchange.stop_piece
#print axioms Collatz.Exchange.stop_piece
#check Collatz.Exchange.two_charges
#print axioms Collatz.Exchange.two_charges
#check Collatz.Exchange.weight_unit
#print axioms Collatz.Exchange.weight_unit
#check Collatz.Exchange.white_test
#print axioms Collatz.Exchange.white_test
#check Collatz.Exchange.width_le
#print axioms Collatz.Exchange.width_le
#check Collatz.Exchange.width_pos
#print axioms Collatz.Exchange.width_pos
#check Collatz.Opportunities.Budget.bounded
#print axioms Collatz.Opportunities.Budget.bounded
#check Collatz.Opportunities.Budget.c_le_d
#print axioms Collatz.Opportunities.Budget.c_le_d
#check Collatz.Opportunities.Budget.c_small
#print axioms Collatz.Opportunities.Budget.c_small
#check Collatz.Opportunities.Budget.decompose
#print axioms Collatz.Opportunities.Budget.decompose
#check Collatz.Opportunities.Budget.dense
#print axioms Collatz.Opportunities.Budget.dense
#check Collatz.Opportunities.Budget.point
#print axioms Collatz.Opportunities.Budget.point
#check Collatz.Opportunities.Budget.sparse_even
#print axioms Collatz.Opportunities.Budget.sparse_even
#check Collatz.Opportunities.Budget.sparse_odd
#print axioms Collatz.Opportunities.Budget.sparse_odd
#check Collatz.Opportunities.Local.class_bound
#print axioms Collatz.Opportunities.Local.class_bound
#check Collatz.Opportunities.Local.next
#print axioms Collatz.Opportunities.Local.next
#check Collatz.Opportunities.Local.step
#print axioms Collatz.Opportunities.Local.step
#check Collatz.Opportunities.Local.windows
#print axioms Collatz.Opportunities.Local.windows
#check Collatz.Opportunities.add_one
#print axioms Collatz.Opportunities.add_one
#check Collatz.Opportunities.admissible
#print axioms Collatz.Opportunities.admissible
#check Collatz.Opportunities.all_words
#print axioms Collatz.Opportunities.all_words
#check Collatz.Opportunities.by_total
#print axioms Collatz.Opportunities.by_total
#check Collatz.Opportunities.change_bounds
#print axioms Collatz.Opportunities.change_bounds
#check Collatz.Opportunities.charge_window
#print axioms Collatz.Opportunities.charge_window
#check Collatz.Opportunities.chosen_card
#print axioms Collatz.Opportunities.chosen_card
#check Collatz.Opportunities.compact_win
#print axioms Collatz.Opportunities.compact_win
#check Collatz.Opportunities.count_core
#print axioms Collatz.Opportunities.count_core
#check Collatz.Opportunities.count_end
#print axioms Collatz.Opportunities.count_end
#check Collatz.Opportunities.count_small
#print axioms Collatz.Opportunities.count_small
#check Collatz.Opportunities.crop_left
#print axioms Collatz.Opportunities.crop_left
#check Collatz.Opportunities.crop_letter
#print axioms Collatz.Opportunities.crop_letter
#check Collatz.Opportunities.crop_ones
#print axioms Collatz.Opportunities.crop_ones
#check Collatz.Opportunities.crop_right
#print axioms Collatz.Opportunities.crop_right
#check Collatz.Opportunities.crop_self
#print axioms Collatz.Opportunities.crop_self
#check Collatz.Opportunities.drift_end
#print axioms Collatz.Opportunities.drift_end
#check Collatz.Opportunities.drift_even
#print axioms Collatz.Opportunities.drift_even
#check Collatz.Opportunities.drift_mix
#print axioms Collatz.Opportunities.drift_mix
#check Collatz.Opportunities.drift_upper
#print axioms Collatz.Opportunities.drift_upper
#check Collatz.Opportunities.drift_zero
#print axioms Collatz.Opportunities.drift_zero
#check Collatz.Opportunities.exp_lower
#print axioms Collatz.Opportunities.exp_lower
#check Collatz.Opportunities.exp_mean
#print axioms Collatz.Opportunities.exp_mean
#check Collatz.Opportunities.exp_tangent
#print axioms Collatz.Opportunities.exp_tangent
#check Collatz.Opportunities.exp_upper
#print axioms Collatz.Opportunities.exp_upper
#check Collatz.Opportunities.fair
#print axioms Collatz.Opportunities.fair
#check Collatz.Opportunities.fair_word
#print axioms Collatz.Opportunities.fair_word
#check Collatz.Opportunities.fiber_card
#print axioms Collatz.Opportunities.fiber_card
#check Collatz.Opportunities.flag_nn
#print axioms Collatz.Opportunities.flag_nn
#check Collatz.Opportunities.from_odd
#print axioms Collatz.Opportunities.from_odd
#check Collatz.Opportunities.half_step
#print axioms Collatz.Opportunities.half_step
#check Collatz.Opportunities.injective
#print axioms Collatz.Opportunities.injective
#check Collatz.Opportunities.look_left
#print axioms Collatz.Opportunities.look_left
#check Collatz.Opportunities.low_count
#print axioms Collatz.Opportunities.low_count
#check Collatz.Opportunities.low_mass
#print axioms Collatz.Opportunities.low_mass
#check Collatz.Opportunities.mark_nn
#print axioms Collatz.Opportunities.mark_nn
#check Collatz.Opportunities.match_mark
#print axioms Collatz.Opportunities.match_mark
#check Collatz.Opportunities.match_white
#print axioms Collatz.Opportunities.match_white
#check Collatz.Opportunities.mean_mass
#print axioms Collatz.Opportunities.mean_mass
#check Collatz.Opportunities.mixed_iff
#print axioms Collatz.Opportunities.mixed_iff
#check Collatz.Opportunities.mixed_match
#print axioms Collatz.Opportunities.mixed_match
#check Collatz.Opportunities.mixed_mean
#print axioms Collatz.Opportunities.mixed_mean
#check Collatz.Opportunities.no
#print axioms Collatz.Opportunities.no
#check Collatz.Opportunities.one_offset
#print axioms Collatz.Opportunities.one_offset
#check Collatz.Opportunities.pair_add
#print axioms Collatz.Opportunities.pair_add
#check Collatz.Opportunities.pair_append
#print axioms Collatz.Opportunities.pair_append
#check Collatz.Opportunities.pair_congr
#print axioms Collatz.Opportunities.pair_congr
#check Collatz.Opportunities.pair_const
#print axioms Collatz.Opportunities.pair_const
#check Collatz.Opportunities.pair_cost
#print axioms Collatz.Opportunities.pair_cost
#check Collatz.Opportunities.pair_free
#print axioms Collatz.Opportunities.pair_free
#check Collatz.Opportunities.pair_mono
#print axioms Collatz.Opportunities.pair_mono
#check Collatz.Opportunities.pair_mul
#print axioms Collatz.Opportunities.pair_mul
#check Collatz.Opportunities.pair_sub
#print axioms Collatz.Opportunities.pair_sub
#check Collatz.Opportunities.pair_sum
#print axioms Collatz.Opportunities.pair_sum
#check Collatz.Opportunities.place_bit
#print axioms Collatz.Opportunities.place_bit
#check Collatz.Opportunities.place_card
#print axioms Collatz.Opportunities.place_card
#check Collatz.Opportunities.place_mem
#print axioms Collatz.Opportunities.place_mem
#check Collatz.Opportunities.pot_cost
#print axioms Collatz.Opportunities.pot_cost
#check Collatz.Opportunities.premium_bound
#print axioms Collatz.Opportunities.premium_bound
#check Collatz.Opportunities.prize_dark
#print axioms Collatz.Opportunities.prize_dark
#check Collatz.Opportunities.prize_mean
#print axioms Collatz.Opportunities.prize_mean
#check Collatz.Opportunities.rank_pair
#print axioms Collatz.Opportunities.rank_pair
#check Collatz.Opportunities.rank_prefix
#print axioms Collatz.Opportunities.rank_prefix
#check Collatz.Opportunities.rank_step
#print axioms Collatz.Opportunities.rank_step
#check Collatz.Opportunities.rare_word
#print axioms Collatz.Opportunities.rare_word
#check Collatz.Opportunities.rebate_bound
#print axioms Collatz.Opportunities.rebate_bound
#check Collatz.Opportunities.rebate_pos
#print axioms Collatz.Opportunities.rebate_pos
#check Collatz.Opportunities.scores
#print axioms Collatz.Opportunities.scores
#check Collatz.Opportunities.shift_hit
#print axioms Collatz.Opportunities.shift_hit
#check Collatz.Opportunities.short_pos
#print axioms Collatz.Opportunities.short_pos
#check Collatz.Opportunities.space
#print axioms Collatz.Opportunities.space
#check Collatz.Opportunities.sparse_win
#print axioms Collatz.Opportunities.sparse_win
#check Collatz.Opportunities.starts_free
#print axioms Collatz.Opportunities.starts_free
#check Collatz.Opportunities.strict_rank
#print axioms Collatz.Opportunities.strict_rank
#check Collatz.Opportunities.swap
#print axioms Collatz.Opportunities.swap
#check Collatz.Opportunities.telescope
#print axioms Collatz.Opportunities.telescope
#check Collatz.Opportunities.trial_bit
#print axioms Collatz.Opportunities.trial_bit
#check Collatz.Opportunities.trial_count
#print axioms Collatz.Opportunities.trial_count
#check Collatz.Opportunities.trial_hit
#print axioms Collatz.Opportunities.trial_hit
#check Collatz.Opportunities.trial_total
#print axioms Collatz.Opportunities.trial_total
#check Collatz.Opportunities.triple_step
#print axioms Collatz.Opportunities.triple_step
#check Collatz.Opportunities.uniform_compare
#print axioms Collatz.Opportunities.uniform_compare
#check Collatz.Opportunities.white
#print axioms Collatz.Opportunities.white
#check Collatz.Opportunities.white_comparison
#print axioms Collatz.Opportunities.white_comparison
#check Collatz.Opportunities.word_bound
#print axioms Collatz.Opportunities.word_bound
#check Collatz.Opportunities.x_bounds
#print axioms Collatz.Opportunities.x_bounds
#check Collatz.Opportunities.yes
#print axioms Collatz.Opportunities.yes
#check Collatz.Opportunities.young_exp
#print axioms Collatz.Opportunities.young_exp
