module

import Collatz

/-!
# Records — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.Moment.Cuts.W_mod
#print axioms Collatz.Moment.Cuts.W_mod
#check Collatz.Moment.Cuts.W_size
#print axioms Collatz.Moment.Cuts.W_size
#check Collatz.Moment.Cuts.Z_mod
#print axioms Collatz.Moment.Cuts.Z_mod
#check Collatz.Moment.Cuts.Z_size
#print axioms Collatz.Moment.Cuts.Z_size
#check Collatz.Moment.Cuts.backward_eq
#print axioms Collatz.Moment.Cuts.backward_eq
#check Collatz.Moment.Cuts.extra_card
#print axioms Collatz.Moment.Cuts.extra_card
#check Collatz.Moment.Cuts.forward_eq
#print axioms Collatz.Moment.Cuts.forward_eq
#check Collatz.Moment.Cuts.glue
#print axioms Collatz.Moment.Cuts.glue
#check Collatz.Moment.Cuts.key_inj
#print axioms Collatz.Moment.Cuts.key_inj
#check Collatz.Moment.Cuts.meet
#print axioms Collatz.Moment.Cuts.meet
#check Collatz.Moment.Cuts.meet_phase
#print axioms Collatz.Moment.Cuts.meet_phase
#check Collatz.Moment.Cuts.read_left
#print axioms Collatz.Moment.Cuts.read_left
#check Collatz.Moment.Cuts.read_right
#print axioms Collatz.Moment.Cuts.read_right
#check Collatz.Moment.Cuts.records
#print axioms Collatz.Moment.Cuts.records
#check Collatz.Moment.Cuts.recover
#print axioms Collatz.Moment.Cuts.recover
#check Collatz.Moment.Cuts.same_end
#print axioms Collatz.Moment.Cuts.same_end
#check Collatz.Moment.Cuts.same_lift
#print axioms Collatz.Moment.Cuts.same_lift
#check Collatz.Moment.Cuts.same_start
#print axioms Collatz.Moment.Cuts.same_start
#check Collatz.Moment.Cuts.tag_range
#print axioms Collatz.Moment.Cuts.tag_range
#check Collatz.Moment.aggregate
#print axioms Collatz.Moment.aggregate
#check Collatz.Moment.averaged
#print axioms Collatz.Moment.averaged
#check Collatz.Moment.charge_split
#print axioms Collatz.Moment.charge_split
#check Collatz.Moment.code_sum
#print axioms Collatz.Moment.code_sum
#check Collatz.Moment.exp_average
#print axioms Collatz.Moment.exp_average
#check Collatz.Moment.exp_split
#print axioms Collatz.Moment.exp_split
#check Collatz.Moment.expectation_sum
#print axioms Collatz.Moment.expectation_sum
#check Collatz.Moment.local_moment
#print axioms Collatz.Moment.local_moment
#check Collatz.Moment.paid
#print axioms Collatz.Moment.paid
#check Collatz.Moment.pair_average
#print axioms Collatz.Moment.pair_average
#check Collatz.Moment.penalty
#print axioms Collatz.Moment.penalty
#check Collatz.Moment.product_mean
#print axioms Collatz.Moment.product_mean
#check Collatz.Moment.product_weight
#print axioms Collatz.Moment.product_weight
#check Collatz.Moment.record_inj
#print axioms Collatz.Moment.record_inj
#check Collatz.Moment.reserve
#print axioms Collatz.Moment.reserve
#check Collatz.Moment.sample_jensen
#print axioms Collatz.Moment.sample_jensen
#check Collatz.Moment.separated_block
#print axioms Collatz.Moment.separated_block
#check Collatz.Moment.sum_moment
#print axioms Collatz.Moment.sum_moment
#check Collatz.Moment.two_ends
#print axioms Collatz.Moment.two_ends
#check Collatz.Moment.zero_carry
#print axioms Collatz.Moment.zero_carry
#check Collatz.RunCost.Enough
#print axioms Collatz.RunCost.Enough
#check Collatz.RunCost.Enough.active
#print axioms Collatz.RunCost.Enough.active
#check Collatz.RunCost.Enough.separate
#print axioms Collatz.RunCost.Enough.separate
#check Collatz.RunCost.Short
#print axioms Collatz.RunCost.Short
#check Collatz.RunCost.Short.valid
#print axioms Collatz.RunCost.Short.valid
#check Collatz.RunCost.Valid
#print axioms Collatz.RunCost.Valid
#check Collatz.RunCost.bill
#print axioms Collatz.RunCost.bill
#check Collatz.RunCost.charge
#print axioms Collatz.RunCost.charge
#check Collatz.RunCost.charge_lower
#print axioms Collatz.RunCost.charge_lower
#check Collatz.RunCost.cost
#print axioms Collatz.RunCost.cost
#check Collatz.RunCost.credit
#print axioms Collatz.RunCost.credit
#check Collatz.RunCost.encode
#print axioms Collatz.RunCost.encode
#check Collatz.RunCost.gap
#print axioms Collatz.RunCost.gap
#check Collatz.RunCost.marked
#print axioms Collatz.RunCost.marked
#check Collatz.RunCost.new_cost
#print axioms Collatz.RunCost.new_cost
#check Collatz.RunCost.one_letter
#print axioms Collatz.RunCost.one_letter
#check Collatz.RunCost.paid_carry
#print axioms Collatz.RunCost.paid_carry
#check Collatz.RunCost.paid_length
#print axioms Collatz.RunCost.paid_length
#check Collatz.RunCost.phase
#print axioms Collatz.RunCost.phase
#check Collatz.RunCost.prefixes
#print axioms Collatz.RunCost.prefixes
#check Collatz.RunCost.price_exact
#print axioms Collatz.RunCost.price_exact
#check Collatz.RunCost.recover
#print axioms Collatz.RunCost.recover
#check Collatz.RunCost.scaled
#print axioms Collatz.RunCost.scaled
#check Collatz.RunCost.segment_moment
#print axioms Collatz.RunCost.segment_moment
#check Collatz.RunCost.shift
#print axioms Collatz.RunCost.shift
#check Collatz.RunCost.transition
#print axioms Collatz.RunCost.transition
#check Collatz.RunCost.whiteAt
#print axioms Collatz.RunCost.whiteAt
#check Collatz.Subspace.External.Schlickewei23
#print axioms Collatz.Subspace.External.Schlickewei23
#check Collatz.Subspace.Grid.Same.propagate
#print axioms Collatz.Subspace.Grid.Same.propagate
#check Collatz.Subspace.Grid.carry_eq
#print axioms Collatz.Subspace.Grid.carry_eq
#check Collatz.Subspace.Grid.growth_powers
#print axioms Collatz.Subspace.Grid.growth_powers
#check Collatz.Subspace.Uniform.frequency
#print axioms Collatz.Subspace.Uniform.frequency
#check Collatz.Subspace.centered_bounds
#print axioms Collatz.Subspace.centered_bounds
#check Collatz.Subspace.diagonal
#print axioms Collatz.Subspace.diagonal
#check Collatz.Subspace.height_est
#print axioms Collatz.Subspace.height_est
#check Collatz.Subspace.large_parameter
#print axioms Collatz.Subspace.large_parameter
#check Collatz.Subspace.line_product
#print axioms Collatz.Subspace.line_product
#check Collatz.Subspace.numerator_mod
#print axioms Collatz.Subspace.numerator_mod
#check Collatz.Subspace.scale_diff
#print axioms Collatz.Subspace.scale_diff
#check Collatz.Subspace.scale_large
#print axioms Collatz.Subspace.scale_large
#check Collatz.Subspace.width
#print axioms Collatz.Subspace.width
#check Collatz.Watch.Agree.at_cut
#print axioms Collatz.Watch.Agree.at_cut
#check Collatz.Watch.Agree.seen_eq
#print axioms Collatz.Watch.Agree.seen_eq
#check Collatz.Watch.Agree.shorter
#print axioms Collatz.Watch.Agree.shorter
#check Collatz.Watch.Agree.signals
#print axioms Collatz.Watch.Agree.signals
#check Collatz.Watch.Agree.visible
#print axioms Collatz.Watch.Agree.visible
#check Collatz.Watch.Agree.white
#print axioms Collatz.Watch.Agree.white
#check Collatz.Watch.Match.eq
#print axioms Collatz.Watch.Match.eq
#check Collatz.Watch.Match.le
#print axioms Collatz.Watch.Match.le
#check Collatz.Watch.Match.of_eq
#print axioms Collatz.Watch.Match.of_eq
#check Collatz.Watch.Match.symm
#print axioms Collatz.Watch.Match.symm
#check Collatz.Watch.Match.trans
#print axioms Collatz.Watch.Match.trans
#check Collatz.Watch.band
#print axioms Collatz.Watch.band
#check Collatz.Watch.before
#print axioms Collatz.Watch.before
#check Collatz.Watch.beyond
#print axioms Collatz.Watch.beyond
#check Collatz.Watch.book_apart
#print axioms Collatz.Watch.book_apart
#check Collatz.Watch.carry_visible
#print axioms Collatz.Watch.carry_visible
#check Collatz.Watch.charge_nn
#print axioms Collatz.Watch.charge_nn
#check Collatz.Watch.charge_price
#print axioms Collatz.Watch.charge_price
#check Collatz.Watch.complete
#print axioms Collatz.Watch.complete
#check Collatz.Watch.cut_bound
#print axioms Collatz.Watch.cut_bound
#check Collatz.Watch.cut_le
#print axioms Collatz.Watch.cut_le
#check Collatz.Watch.fee_bound
#print axioms Collatz.Watch.fee_bound
#check Collatz.Watch.fee_length
#print axioms Collatz.Watch.fee_length
#check Collatz.Watch.fee_pos
#print axioms Collatz.Watch.fee_pos
#check Collatz.Watch.first_black
#print axioms Collatz.Watch.first_black
#check Collatz.Watch.first_nn
#print axioms Collatz.Watch.first_nn
#check Collatz.Watch.free
#print axioms Collatz.Watch.free
#check Collatz.Watch.geometric
#print axioms Collatz.Watch.geometric
#check Collatz.Watch.grid_ext
#print axioms Collatz.Watch.grid_ext
#check Collatz.Watch.in_book
#print axioms Collatz.Watch.in_book
#check Collatz.Watch.label_exists
#print axioms Collatz.Watch.label_exists
#check Collatz.Watch.length_bound
#print axioms Collatz.Watch.length_bound
#check Collatz.Watch.less
#print axioms Collatz.Watch.less
#check Collatz.Watch.lift_mono
#print axioms Collatz.Watch.lift_mono
#check Collatz.Watch.lift_of_sum
#print axioms Collatz.Watch.lift_of_sum
#check Collatz.Watch.matching_rep
#print axioms Collatz.Watch.matching_rep
#check Collatz.Watch.no_signal
#print axioms Collatz.Watch.no_signal
#check Collatz.Watch.number_bound
#print axioms Collatz.Watch.number_bound
#check Collatz.Watch.number_spec
#print axioms Collatz.Watch.number_spec
#check Collatz.Watch.oneScale_nn
#print axioms Collatz.Watch.oneScale_nn
#check Collatz.Watch.ones_after
#print axioms Collatz.Watch.ones_after
#check Collatz.Watch.ones_last
#print axioms Collatz.Watch.ones_last
#check Collatz.Watch.pay
#print axioms Collatz.Watch.pay
#check Collatz.Watch.piece_mass
#print axioms Collatz.Watch.piece_mass
#check Collatz.Watch.positive
#print axioms Collatz.Watch.positive
#check Collatz.Watch.prefix_eq
#print axioms Collatz.Watch.prefix_eq
#check Collatz.Watch.price_pos
#print axioms Collatz.Watch.price_pos
#check Collatz.Watch.radius_bound
#print axioms Collatz.Watch.radius_bound
#check Collatz.Watch.range_initial
#print axioms Collatz.Watch.range_initial
#check Collatz.Watch.range_whole
#print axioms Collatz.Watch.range_whole
#check Collatz.Watch.ranges
#print axioms Collatz.Watch.ranges
#check Collatz.Watch.real_carry
#print axioms Collatz.Watch.real_carry
#check Collatz.Watch.rees
#print axioms Collatz.Watch.rees
#check Collatz.Watch.remaining
#print axioms Collatz.Watch.remaining
#check Collatz.Watch.rep_bound
#print axioms Collatz.Watch.rep_bound
#check Collatz.Watch.rep_mod
#print axioms Collatz.Watch.rep_mod
#check Collatz.Watch.room
#print axioms Collatz.Watch.room
#check Collatz.Watch.same_charge
#print axioms Collatz.Watch.same_charge
#check Collatz.Watch.same_num
#print axioms Collatz.Watch.same_num
#check Collatz.Watch.scale_down
#print axioms Collatz.Watch.scale_down
#check Collatz.Watch.scale_sum
#print axioms Collatz.Watch.scale_sum
#check Collatz.Watch.seen_add
#print axioms Collatz.Watch.seen_add
#check Collatz.Watch.seen_pos
#print axioms Collatz.Watch.seen_pos
#check Collatz.Watch.share_sum
#print axioms Collatz.Watch.share_sum
#check Collatz.Watch.signal
#print axioms Collatz.Watch.signal
#check Collatz.Watch.signals_exist
#print axioms Collatz.Watch.signals_exist
#check Collatz.Watch.step_price
#print axioms Collatz.Watch.step_price
#check Collatz.Watch.tag_total
#print axioms Collatz.Watch.tag_total
#check Collatz.Watch.tail_card
#print axioms Collatz.Watch.tail_card
#check Collatz.Watch.unfinished
#print axioms Collatz.Watch.unfinished
#check Collatz.Watch.unfinished_mass
#print axioms Collatz.Watch.unfinished_mass
#check Collatz.Watch.visible_black
#print axioms Collatz.Watch.visible_black
#check Collatz.Watch.visible_of_eq
#print axioms Collatz.Watch.visible_of_eq
