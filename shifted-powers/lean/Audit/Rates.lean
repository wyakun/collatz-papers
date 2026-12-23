module

import Collatz.Rates.Main

/-! Survival and endpoint estimates from the integer experiment. -/

#check Collatz.Rates.SameOrder
#print axioms Collatz.Rates.SameOrder

#check Collatz.Rates.SameOrder.div
#print axioms Collatz.Rates.SameOrder.div

#check Collatz.Rates.order_scaled
#print axioms Collatz.Rates.order_scaled

#check Collatz.Rates.conditional
#print axioms Collatz.Rates.conditional

#check Collatz.Rates.conditional_counts
#print axioms Collatz.Rates.conditional_counts

#check Collatz.Rates.rate_pos
#print axioms Collatz.Rates.rate_pos

#check Collatz.Rates.gap
#print axioms Collatz.Rates.gap

#check Collatz.Rates.entropy_gap
#print axioms Collatz.Rates.entropy_gap

#check Collatz.Rates.square_survival
#print axioms Collatz.Rates.square_survival

#check Collatz.Rates.square_endpoint
#print axioms Collatz.Rates.square_endpoint

#check Collatz.Rates.square_conditional
#print axioms Collatz.Rates.square_conditional

#check Collatz.Rates.higher_survival
#print axioms Collatz.Rates.higher_survival

#check Collatz.Rates.higher_endpoint
#print axioms Collatz.Rates.higher_endpoint

#check Collatz.Rates.higher_conditional
#print axioms Collatz.Rates.higher_conditional

#check Collatz.Powers.shifted_sign
#print axioms Collatz.Powers.shifted_sign

#check Collatz.Powers.actual_survival
#print axioms Collatz.Powers.actual_survival

#check Collatz.Powers.actual_endpoint
#print axioms Collatz.Powers.actual_endpoint

#check Collatz.Powers.shell_sum
#print axioms Collatz.Powers.shell_sum

#check Collatz.Powers.tail_sum
#print axioms Collatz.Powers.tail_sum

#check Collatz.Powers.probability_law
#print axioms Collatz.Powers.probability_law

#check Collatz.Powers.probability_bounds
#print axioms Collatz.Powers.probability_bounds

#check Collatz.Rates.safe_iff
#print axioms Collatz.Rates.safe_iff

#check Collatz.Rates.high_iff
#print axioms Collatz.Rates.high_iff

#check Collatz.Rates.survival_as
#print axioms Collatz.Rates.survival_as

#check Collatz.Rates.endpoint_as
#print axioms Collatz.Rates.endpoint_as

#check Collatz.Rates.slope
#print axioms Collatz.Rates.slope

#check Collatz.Rates.slope_bounds
#print axioms Collatz.Rates.slope_bounds

#check Collatz.Rates.qd
#print axioms Collatz.Rates.qd

#check Collatz.Rates.qd_equation
#print axioms Collatz.Rates.qd_equation

#check Collatz.Rates.qd_half
#print axioms Collatz.Rates.qd_half

#check Collatz.Rates.qd_lt_slope
#print axioms Collatz.Rates.qd_lt_slope

#check Collatz.Rates.slope_lt_q2
#print axioms Collatz.Rates.slope_lt_q2

#check Collatz.Rates.bar_gt
#print axioms Collatz.Rates.bar_gt

#check Collatz.Rates.bar_le
#print axioms Collatz.Rates.bar_le

#check Collatz.Rates.rho
#print axioms Collatz.Rates.rho

#check Collatz.Rates.J
#print axioms Collatz.Rates.J

#check Collatz.Rates.rate
#print axioms Collatz.Rates.rate

#check Collatz.Rates.J_score
#print axioms Collatz.Rates.J_score

#check Collatz.Rates.J_square
#print axioms Collatz.Rates.J_square

#check Collatz.Rates.J_higher
#print axioms Collatz.Rates.J_higher

#check Collatz.Rates.geometric_square
#print axioms Collatz.Rates.geometric_square

#check Collatz.Rates.flat_higher
#print axioms Collatz.Rates.flat_higher

#check Collatz.Rates.scale_bounds
#print axioms Collatz.Rates.scale_bounds

#check Collatz.Rates.score_max
#print axioms Collatz.Rates.score_max

#check Collatz.Rates.J_pos
#print axioms Collatz.Rates.J_pos

#check Collatz.Rates.part
#print axioms Collatz.Rates.part

#check Collatz.Rates.stop
#print axioms Collatz.Rates.stop

#check Collatz.Rates.stop_iff
#print axioms Collatz.Rates.stop_iff

#check Collatz.Rates.fitted
#print axioms Collatz.Rates.fitted

#check Collatz.Rates.truncated
#print axioms Collatz.Rates.truncated

#check Collatz.Rates.omitted_scale
#print axioms Collatz.Rates.omitted_scale

#check Collatz.Rates.cost
#print axioms Collatz.Rates.cost

#check Collatz.Rates.Slice
#print axioms Collatz.Rates.Slice

#check Collatz.Rates.mass
#print axioms Collatz.Rates.mass

#check Collatz.Rates.fair_word
#print axioms Collatz.Rates.fair_word

#check Collatz.Rates.tilt_factor
#print axioms Collatz.Rates.tilt_factor

#check Collatz.Rates.tilted_word
#print axioms Collatz.Rates.tilted_word

#check Collatz.Rates.part_sum
#print axioms Collatz.Rates.part_sum

#check Collatz.Rates.measure_change
#print axioms Collatz.Rates.measure_change

#check Collatz.Rates.term_lower
#print axioms Collatz.Rates.term_lower

#check Collatz.Rates.launch
#print axioms Collatz.Rates.launch

#check Collatz.Rates.finish
#print axioms Collatz.Rates.finish

#check Collatz.Rates.finish_pos
#print axioms Collatz.Rates.finish_pos

#check Collatz.Rates.finish_le
#print axioms Collatz.Rates.finish_le

#check Collatz.Rates.end_height
#print axioms Collatz.Rates.end_height

#check Collatz.Rates.safe_suffix
#print axioms Collatz.Rates.safe_suffix

#check Collatz.Rates.slice_bridge
#print axioms Collatz.Rates.slice_bridge

#check Collatz.Rates.slice_forward
#print axioms Collatz.Rates.slice_forward

#check Collatz.Rates.slice_reverse
#print axioms Collatz.Rates.slice_reverse

#check Collatz.Rates.wt
#print axioms Collatz.Rates.wt

#check Collatz.Rates.E
#print axioms Collatz.Rates.E

#check Collatz.Rates.prob
#print axioms Collatz.Rates.prob

#check Collatz.Rates.E_step
#print axioms Collatz.Rates.E_step

#check Collatz.Rates.E_const
#print axioms Collatz.Rates.E_const

#check Collatz.Rates.stein
#print axioms Collatz.Rates.stein

#check Collatz.Rates.centered
#print axioms Collatz.Rates.centered

#check Collatz.Rates.mean
#print axioms Collatz.Rates.mean

#check Collatz.Rates.variance
#print axioms Collatz.Rates.variance

#check Collatz.Rates.fourth
#print axioms Collatz.Rates.fourth

#check Collatz.Rates.fourth_le
#print axioms Collatz.Rates.fourth_le

#check Collatz.Rates.mean_abs_upper
#print axioms Collatz.Rates.mean_abs_upper

#check Collatz.Rates.mean_abs_lower
#print axioms Collatz.Rates.mean_abs_lower

#check Collatz.Rates.atom
#print axioms Collatz.Rates.atom

#check Collatz.Rates.rt
#print axioms Collatz.Rates.rt

#check Collatz.Rates.atom_formula
#print axioms Collatz.Rates.atom_formula

#check Collatz.Rates.atom_upper
#print axioms Collatz.Rates.atom_upper

#check Collatz.Rates.atom_lower
#print axioms Collatz.Rates.atom_lower

#check Collatz.Rates.height
#print axioms Collatz.Rates.height

#check Collatz.Rates.Above
#print axioms Collatz.Rates.Above

#check Collatz.Rates.stay
#print axioms Collatz.Rates.stay

#check Collatz.Rates.stay_step
#print axioms Collatz.Rates.stay_step

#check Collatz.Rates.stay_upper
#print axioms Collatz.Rates.stay_upper

#check Collatz.Rates.Bridge
#print axioms Collatz.Rates.Bridge

#check Collatz.Rates.count_append
#print axioms Collatz.Rates.count_append

#check Collatz.Rates.wt_append
#print axioms Collatz.Rates.wt_append

#check Collatz.Rates.E_append
#print axioms Collatz.Rates.E_append

#check Collatz.Rates.prob_rev
#print axioms Collatz.Rates.prob_rev

#check Collatz.Rates.three_blocks
#print axioms Collatz.Rates.three_blocks

#check Collatz.Rates.above_left
#print axioms Collatz.Rates.above_left

#check Collatz.Rates.above_right
#print axioms Collatz.Rates.above_right

#check Collatz.Rates.ballot
#print axioms Collatz.Rates.ballot

#check Collatz.Rates.minimum_count
#print axioms Collatz.Rates.minimum_count

#check Collatz.Rates.count_rot
#print axioms Collatz.Rates.count_rot

#check Collatz.Rates.height_rot
#print axioms Collatz.Rates.height_rot

#check Collatz.Rates.good_rotations
#print axioms Collatz.Rates.good_rotations

#check Collatz.Rates.rotation_bound
#print axioms Collatz.Rates.rotation_bound

#check Collatz.Rates.poly
#print axioms Collatz.Rates.poly

#check Collatz.Rates.geom
#print axioms Collatz.Rates.geom

#check Collatz.Rates.geom_bound
#print axioms Collatz.Rates.geom_bound

#check Collatz.Rates.geom_term
#print axioms Collatz.Rates.geom_term

#check Collatz.Rates.geom_plain
#print axioms Collatz.Rates.geom_plain

#check Collatz.Rates.large_square
#print axioms Collatz.Rates.large_square

#check Collatz.Rates.long_square
#print axioms Collatz.Rates.long_square

#check Collatz.Rates.square_tail_time
#print axioms Collatz.Rates.square_tail_time

#check Collatz.Rates.mass_high
#print axioms Collatz.Rates.mass_high

#check Collatz.Rates.bridge_bound
#print axioms Collatz.Rates.bridge_bound

#check Collatz.Rates.local_endpoint
#print axioms Collatz.Rates.local_endpoint

#check Collatz.Rates.local_survival
#print axioms Collatz.Rates.local_survival

#check Collatz.Rates.transfer_time
#print axioms Collatz.Rates.transfer_time

#check Collatz.Rates.sq_part
#print axioms Collatz.Rates.sq_part

#check Collatz.Rates.sq_rest
#print axioms Collatz.Rates.sq_rest

#check Collatz.Rates.sq_upper
#print axioms Collatz.Rates.sq_upper

#check Collatz.Rates.square_endpoint_upper
#print axioms Collatz.Rates.square_endpoint_upper

#check Collatz.Rates.square_survival_upper
#print axioms Collatz.Rates.square_survival_upper

#check Collatz.Rates.Ready
#print axioms Collatz.Rates.Ready

#check Collatz.Rates.seed_index
#print axioms Collatz.Rates.seed_index

#check Collatz.Rates.seed_length
#print axioms Collatz.Rates.seed_length

#check Collatz.Rates.seed_count
#print axioms Collatz.Rates.seed_count

#check Collatz.Rates.seed_height
#print axioms Collatz.Rates.seed_height

#check Collatz.Rates.seed_bounds
#print axioms Collatz.Rates.seed_bounds

#check Collatz.Rates.seed_atom
#print axioms Collatz.Rates.seed_atom

#check Collatz.Rates.seed_endpoint
#print axioms Collatz.Rates.seed_endpoint

#check Collatz.Rates.seed_survival
#print axioms Collatz.Rates.seed_survival

#check Collatz.Rates.ready_eventually
#print axioms Collatz.Rates.ready_eventually

#check Collatz.Rates.sqLower_pos
#print axioms Collatz.Rates.sqLower_pos

#check Collatz.Rates.square_endpoint_lower
#print axioms Collatz.Rates.square_endpoint_lower

#check Collatz.Rates.square_survival_lower
#print axioms Collatz.Rates.square_survival_lower

#check Collatz.Rates.zc
#print axioms Collatz.Rates.zc

#check Collatz.Rates.hit
#print axioms Collatz.Rates.hit

#check Collatz.Rates.passed
#print axioms Collatz.Rates.passed

#check Collatz.Rates.zc_mean
#print axioms Collatz.Rates.zc_mean

#check Collatz.Rates.passed_step
#print axioms Collatz.Rates.passed_step

#check Collatz.Rates.waiting
#print axioms Collatz.Rates.waiting

#check Collatz.Rates.waiting_upper
#print axioms Collatz.Rates.waiting_upper

#check Collatz.Rates.passed_bound
#print axioms Collatz.Rates.passed_bound

#check Collatz.Rates.waiting_lower
#print axioms Collatz.Rates.waiting_lower

#check Collatz.Rates.hit_pad
#print axioms Collatz.Rates.hit_pad

#check Collatz.Rates.mass_hit
#print axioms Collatz.Rates.mass_hit

#check Collatz.Rates.free_inj
#print axioms Collatz.Rates.free_inj

#check Collatz.Rates.layers_hit
#print axioms Collatz.Rates.layers_hit

#check Collatz.Rates.flat_sum
#print axioms Collatz.Rates.flat_sum

#check Collatz.Rates.higher_endpoint_upper
#print axioms Collatz.Rates.higher_endpoint_upper

#check Collatz.Rates.Window
#print axioms Collatz.Rates.Window

#check Collatz.Rates.margin
#print axioms Collatz.Rates.margin

#check Collatz.Rates.margin_pos
#print axioms Collatz.Rates.margin_pos

#check Collatz.Rates.window_exists
#print axioms Collatz.Rates.window_exists

#check Collatz.Rates.windows_eventually
#print axioms Collatz.Rates.windows_eventually

#check Collatz.Rates.Window.density
#print axioms Collatz.Rates.Window.density

#check Collatz.Rates.Window.padding
#print axioms Collatz.Rates.Window.padding

#check Collatz.Rates.reverse_height
#print axioms Collatz.Rates.reverse_height

#check Collatz.Rates.reverse_seed
#print axioms Collatz.Rates.reverse_seed

#check Collatz.Rates.layers_lower
#print axioms Collatz.Rates.layers_lower

#check Collatz.Rates.hiLower_pos
#print axioms Collatz.Rates.hiLower_pos

#check Collatz.Rates.higher_survival_lower
#print axioms Collatz.Rates.higher_survival_lower
