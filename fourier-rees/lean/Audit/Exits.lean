module

import Collatz

/-!
# Exits — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.Barrier.Candidate
#print axioms Collatz.Barrier.Candidate
#check Collatz.Barrier.Candidate.count_span
#print axioms Collatz.Barrier.Candidate.count_span
#check Collatz.Barrier.Candidate.drift_lower
#print axioms Collatz.Barrier.Candidate.drift_lower
#check Collatz.Barrier.Candidate.time_span
#print axioms Collatz.Barrier.Candidate.time_span
#check Collatz.Barrier.Candidate.total_span
#print axioms Collatz.Barrier.Candidate.total_span
#check Collatz.Barrier.crossing
#print axioms Collatz.Barrier.crossing
#check Collatz.Barrier.drift
#print axioms Collatz.Barrier.drift
#check Collatz.Barrier.envelope
#print axioms Collatz.Barrier.envelope
#check Collatz.Barrier.increment
#print axioms Collatz.Barrier.increment
#check Collatz.Barrier.pairLaw
#print axioms Collatz.Barrier.pairLaw
#check Collatz.Barrier.pair_mean
#print axioms Collatz.Barrier.pair_mean
#check Collatz.Barrier.path_probability
#print axioms Collatz.Barrier.path_probability
#check Collatz.Barrier.position
#print axioms Collatz.Barrier.position
#check Collatz.Barrier.positive
#print axioms Collatz.Barrier.positive
#check Collatz.Barrier.step
#print axioms Collatz.Barrier.step
#check Collatz.Barrier.survive
#print axioms Collatz.Barrier.survive
#check Collatz.Barrier.variance
#print axioms Collatz.Barrier.variance
#check Collatz.Barrier.width
#print axioms Collatz.Barrier.width
#check Collatz.BinaryExit.Break.factor
#print axioms Collatz.BinaryExit.Break.factor
#check Collatz.BinaryExit.advance
#print axioms Collatz.BinaryExit.advance
#check Collatz.BinaryExit.after_le
#print axioms Collatz.BinaryExit.after_le
#check Collatz.BinaryExit.after_modulus
#print axioms Collatz.BinaryExit.after_modulus
#check Collatz.BinaryExit.band
#print axioms Collatz.BinaryExit.band
#check Collatz.BinaryExit.cancel_four
#print axioms Collatz.BinaryExit.cancel_four
#check Collatz.BinaryExit.copowers
#print axioms Collatz.BinaryExit.copowers
#check Collatz.BinaryExit.dev_bound
#print axioms Collatz.BinaryExit.dev_bound
#check Collatz.BinaryExit.earlier
#print axioms Collatz.BinaryExit.earlier
#check Collatz.BinaryExit.factor_pos
#print axioms Collatz.BinaryExit.factor_pos
#check Collatz.BinaryExit.few_nn
#print axioms Collatz.BinaryExit.few_nn
#check Collatz.BinaryExit.hit_count
#print axioms Collatz.BinaryExit.hit_count
#check Collatz.BinaryExit.indicator_nn
#print axioms Collatz.BinaryExit.indicator_nn
#check Collatz.BinaryExit.initial_size
#print axioms Collatz.BinaryExit.initial_size
#check Collatz.BinaryExit.letters_bound
#print axioms Collatz.BinaryExit.letters_bound
#check Collatz.BinaryExit.lift_size
#print axioms Collatz.BinaryExit.lift_size
#check Collatz.BinaryExit.limited
#print axioms Collatz.BinaryExit.limited
#check Collatz.BinaryExit.merge
#print axioms Collatz.BinaryExit.merge
#check Collatz.BinaryExit.near_nn
#print axioms Collatz.BinaryExit.near_nn
#check Collatz.BinaryExit.on_compact
#print axioms Collatz.BinaryExit.on_compact
#check Collatz.BinaryExit.origin
#print axioms Collatz.BinaryExit.origin
#check Collatz.BinaryExit.quotient
#print axioms Collatz.BinaryExit.quotient
#check Collatz.BinaryExit.rees
#print axioms Collatz.BinaryExit.rees
#check Collatz.BinaryExit.root_scale
#print axioms Collatz.BinaryExit.root_scale
#check Collatz.BinaryExit.sd_pos
#print axioms Collatz.BinaryExit.sd_pos
#check Collatz.BinaryExit.sd_sq
#print axioms Collatz.BinaryExit.sd_sq
#check Collatz.BinaryExit.seen_mono
#print axioms Collatz.BinaryExit.seen_mono
#check Collatz.BinaryExit.spread
#print axioms Collatz.BinaryExit.spread
#check Collatz.BinaryExit.test_exp
#print axioms Collatz.BinaryExit.test_exp
#check Collatz.BinaryExit.test_pow
#print axioms Collatz.BinaryExit.test_pow
#check Collatz.BinaryExit.tiny_later
#print axioms Collatz.BinaryExit.tiny_later
#check Collatz.BinaryExit.unit_exists
#print axioms Collatz.BinaryExit.unit_exists
#check Collatz.BinaryExit.waste
#print axioms Collatz.BinaryExit.waste
#check Collatz.Digits.Bases
#print axioms Collatz.Digits.Bases
#check Collatz.Digits.Bases.candidates
#print axioms Collatz.Digits.Bases.candidates
#check Collatz.Digits.Bases.current
#print axioms Collatz.Digits.Bases.current
#check Collatz.Digits.Bases.interval_bound
#print axioms Collatz.Digits.Bases.interval_bound
#check Collatz.Digits.Bases.lower
#print axioms Collatz.Digits.Bases.lower
#check Collatz.Digits.Bases.price_bound
#print axioms Collatz.Digits.Bases.price_bound
#check Collatz.Digits.Bases.price_pair
#print axioms Collatz.Digits.Bases.price_pair
#check Collatz.Digits.Bases.step
#print axioms Collatz.Digits.Bases.step
#check Collatz.Digits.binary
#print axioms Collatz.Digits.binary
#check Collatz.Digits.congruent_hits
#print axioms Collatz.Digits.congruent_hits
#check Collatz.Digits.either_side
#print axioms Collatz.Digits.either_side
#check Collatz.Digits.exceptional
#print axioms Collatz.Digits.exceptional
#check Collatz.Digits.exceptions
#print axioms Collatz.Digits.exceptions
#check Collatz.Digits.hits
#print axioms Collatz.Digits.hits
#check Collatz.Digits.interval_cost
#print axioms Collatz.Digits.interval_cost
#check Collatz.Digits.interval_exceptions
#print axioms Collatz.Digits.interval_exceptions
#check Collatz.Digits.inverse_spec
#print axioms Collatz.Digits.inverse_spec
#check Collatz.Digits.lift
#print axioms Collatz.Digits.lift
#check Collatz.Digits.long_interval
#print axioms Collatz.Digits.long_interval
#check Collatz.Digits.lower_queries
#print axioms Collatz.Digits.lower_queries
#check Collatz.Digits.one_step
#print axioms Collatz.Digits.one_step
#check Collatz.Digits.period
#print axioms Collatz.Digits.period
#check Collatz.Digits.period_cost
#print axioms Collatz.Digits.period_cost
#check Collatz.Digits.price_exp
#print axioms Collatz.Digits.price_exp
#check Collatz.Digits.query
#print axioms Collatz.Digits.query
#check Collatz.Digits.start_spec
#print axioms Collatz.Digits.start_spec
#check Collatz.Digits.ternary
#print axioms Collatz.Digits.ternary
#check Collatz.Digits.turn_success
#print axioms Collatz.Digits.turn_success
#check Collatz.Digits.upper_query
#print axioms Collatz.Digits.upper_query
#check Collatz.Digits.weight_period
#print axioms Collatz.Digits.weight_period
#check Collatz.MarkSpacing.A_form
#print axioms Collatz.MarkSpacing.A_form
#check Collatz.MarkSpacing.A_small
#print axioms Collatz.MarkSpacing.A_small
#check Collatz.MarkSpacing.A_upper
#print axioms Collatz.MarkSpacing.A_upper
#check Collatz.MarkSpacing.B_pos
#print axioms Collatz.MarkSpacing.B_pos
#check Collatz.MarkSpacing.B_small
#print axioms Collatz.MarkSpacing.B_small
#check Collatz.MarkSpacing.B_upper
#print axioms Collatz.MarkSpacing.B_upper
#check Collatz.MarkSpacing.Good.amplitude
#print axioms Collatz.MarkSpacing.Good.amplitude
#check Collatz.MarkSpacing.Good.count_diff
#print axioms Collatz.MarkSpacing.Good.count_diff
#check Collatz.MarkSpacing.Good.drift_diff
#print axioms Collatz.MarkSpacing.Good.drift_diff
#check Collatz.MarkSpacing.Good.scaled_drift
#print axioms Collatz.MarkSpacing.Good.scaled_drift
#check Collatz.MarkSpacing.Good.size_le
#print axioms Collatz.MarkSpacing.Good.size_le
#check Collatz.MarkSpacing.Good.strip
#print axioms Collatz.MarkSpacing.Good.strip
#check Collatz.MarkSpacing.Good.time_diff
#print axioms Collatz.MarkSpacing.Good.time_diff
#check Collatz.MarkSpacing.U_mul
#print axioms Collatz.MarkSpacing.U_mul
#check Collatz.MarkSpacing.U_nn
#print axioms Collatz.MarkSpacing.U_nn
#check Collatz.MarkSpacing.U_small
#print axioms Collatz.MarkSpacing.U_small
#check Collatz.MarkSpacing.abs_diff_exp
#print axioms Collatz.MarkSpacing.abs_diff_exp
#check Collatz.MarkSpacing.base_pos
#print axioms Collatz.MarkSpacing.base_pos
#check Collatz.MarkSpacing.base_power
#print axioms Collatz.MarkSpacing.base_power
#check Collatz.MarkSpacing.constant_pos
#print axioms Collatz.MarkSpacing.constant_pos
#check Collatz.MarkSpacing.depth_large
#print axioms Collatz.MarkSpacing.depth_large
#check Collatz.MarkSpacing.depth_le_base
#print axioms Collatz.MarkSpacing.depth_le_base
#check Collatz.MarkSpacing.depth_pos
#print axioms Collatz.MarkSpacing.depth_pos
#check Collatz.MarkSpacing.diff_exp
#print axioms Collatz.MarkSpacing.diff_exp
#check Collatz.MarkSpacing.dilate
#print axioms Collatz.MarkSpacing.dilate
#check Collatz.MarkSpacing.fastCost_pos
#print axioms Collatz.MarkSpacing.fastCost_pos
#check Collatz.MarkSpacing.form
#print axioms Collatz.MarkSpacing.form
#check Collatz.MarkSpacing.growth
#print axioms Collatz.MarkSpacing.growth
#check Collatz.MarkSpacing.inexpensive
#print axioms Collatz.MarkSpacing.inexpensive
#check Collatz.MarkSpacing.log4_le
#print axioms Collatz.MarkSpacing.log4_le
#check Collatz.MarkSpacing.log4_pos
#print axioms Collatz.MarkSpacing.log4_pos
#check Collatz.MarkSpacing.log4_upper
#print axioms Collatz.MarkSpacing.log4_upper
#check Collatz.MarkSpacing.nonzero
#print axioms Collatz.MarkSpacing.nonzero
#check Collatz.MarkSpacing.root_base
#print axioms Collatz.MarkSpacing.root_base
#check Collatz.MarkSpacing.scale_size
#print axioms Collatz.MarkSpacing.scale_size
#check Collatz.MarkSpacing.span_count
#print axioms Collatz.MarkSpacing.span_count
#check Collatz.MarkSpacing.step_bound
#print axioms Collatz.MarkSpacing.step_bound
#check Collatz.MarkSpacing.step_le
#print axioms Collatz.MarkSpacing.step_le
#check Collatz.MarkSpacing.sum_increment
#print axioms Collatz.MarkSpacing.sum_increment
#check Collatz.MarkSpacing.target
#print axioms Collatz.MarkSpacing.target
#check Collatz.MarkSpacing.target_le
#print axioms Collatz.MarkSpacing.target_le
#check Collatz.MarkSpacing.v_large
#print axioms Collatz.MarkSpacing.v_large
#check Collatz.MarkSpacing.v_pos
#print axioms Collatz.MarkSpacing.v_pos
#check Collatz.MarkSpacing.v_real
#print axioms Collatz.MarkSpacing.v_real
#check Collatz.MarkSpacing.variance_factor
#print axioms Collatz.MarkSpacing.variance_factor
#check Collatz.MarkSpacing.variance_lower
#print axioms Collatz.MarkSpacing.variance_lower
#check Collatz.MarkSpacing.variance_pos
#print axioms Collatz.MarkSpacing.variance_pos
#check Collatz.MarkSpacing.weaken
#print axioms Collatz.MarkSpacing.weaken
#check Collatz.RealDecay.allowance_mean
#print axioms Collatz.RealDecay.allowance_mean
#check Collatz.RealDecay.allowance_nn
#print axioms Collatz.RealDecay.allowance_nn
#check Collatz.RealDecay.at_most_one
#print axioms Collatz.RealDecay.at_most_one
#check Collatz.RealDecay.band
#print axioms Collatz.RealDecay.band
#check Collatz.RealDecay.budget_pos
#print axioms Collatz.RealDecay.budget_pos
#check Collatz.RealDecay.candidates_nn
#print axioms Collatz.RealDecay.candidates_nn
#check Collatz.RealDecay.coarse
#print axioms Collatz.RealDecay.coarse
#check Collatz.RealDecay.coarsen
#print axioms Collatz.RealDecay.coarsen
#check Collatz.RealDecay.covered
#print axioms Collatz.RealDecay.covered
#check Collatz.RealDecay.cutoff
#print axioms Collatz.RealDecay.cutoff
#check Collatz.RealDecay.deviations_mean
#print axioms Collatz.RealDecay.deviations_mean
#check Collatz.RealDecay.deviations_nn
#print axioms Collatz.RealDecay.deviations_nn
#check Collatz.RealDecay.error_bound
#print axioms Collatz.RealDecay.error_bound
#check Collatz.RealDecay.error_pos
#print axioms Collatz.RealDecay.error_pos
#check Collatz.RealDecay.exp_inv
#print axioms Collatz.RealDecay.exp_inv
#check Collatz.RealDecay.exp_small
#print axioms Collatz.RealDecay.exp_small
#check Collatz.RealDecay.exponent
#print axioms Collatz.RealDecay.exponent
#check Collatz.RealDecay.initial_bound
#print axioms Collatz.RealDecay.initial_bound
#check Collatz.RealDecay.large_error
#print axioms Collatz.RealDecay.large_error
#check Collatz.RealDecay.major_pos
#print axioms Collatz.RealDecay.major_pos
#check Collatz.RealDecay.power_price
#print axioms Collatz.RealDecay.power_price
#check Collatz.RealDecay.rees
#print axioms Collatz.RealDecay.rees
#check Collatz.RealDecay.shock_bad
#print axioms Collatz.RealDecay.shock_bad
#check Collatz.RealDecay.shock_nn
#print axioms Collatz.RealDecay.shock_nn
#check Collatz.RealDecay.tilt_pos
#print axioms Collatz.RealDecay.tilt_pos
#check Collatz.RealDecay.tilt_small
#print axioms Collatz.RealDecay.tilt_small
#check Collatz.RealDecay.tilt_width
#print axioms Collatz.RealDecay.tilt_width
#check Collatz.RealGrid.Exit.amplitude
#print axioms Collatz.RealGrid.Exit.amplitude
#check Collatz.RealGrid.Exit.count
#print axioms Collatz.RealGrid.Exit.count
#check Collatz.RealGrid.Exit.good
#print axioms Collatz.RealGrid.Exit.good
#check Collatz.RealGrid.Exit.last
#print axioms Collatz.RealGrid.Exit.last
#check Collatz.RealGrid.Exit.nonneg
#print axioms Collatz.RealGrid.Exit.nonneg
#check Collatz.RealGrid.Exit.over_bound
#print axioms Collatz.RealGrid.Exit.over_bound
#check Collatz.RealGrid.Exit.past
#print axioms Collatz.RealGrid.Exit.past
#check Collatz.RealGrid.Exit.recorded
#print axioms Collatz.RealGrid.Exit.recorded
#check Collatz.RealGrid.Lift.color
#print axioms Collatz.RealGrid.Lift.color
#check Collatz.RealGrid.Lift.size
#print axioms Collatz.RealGrid.Lift.size
#check Collatz.RealGrid.Lift.translate
#print axioms Collatz.RealGrid.Lift.translate
#check Collatz.RealGrid.Lift.visible
#print axioms Collatz.RealGrid.Lift.visible
#check Collatz.RealGrid.above_iff
#print axioms Collatz.RealGrid.above_iff
#check Collatz.RealGrid.abs_away
#print axioms Collatz.RealGrid.abs_away
#check Collatz.RealGrid.amplify
#print axioms Collatz.RealGrid.amplify
#check Collatz.RealGrid.black_raw
#print axioms Collatz.RealGrid.black_raw
#check Collatz.RealGrid.enough
#print axioms Collatz.RealGrid.enough
#check Collatz.RealGrid.first_point
#print axioms Collatz.RealGrid.first_point
#check Collatz.RealGrid.high
#print axioms Collatz.RealGrid.high
#check Collatz.RealGrid.lift_exists
#print axioms Collatz.RealGrid.lift_exists
#check Collatz.RealGrid.low
#print axioms Collatz.RealGrid.low
#check Collatz.RealGrid.marked_subset
#print axioms Collatz.RealGrid.marked_subset
#check Collatz.RealGrid.num_empty
#print axioms Collatz.RealGrid.num_empty
#check Collatz.RealGrid.phase_zero
#print axioms Collatz.RealGrid.phase_zero
#check Collatz.RealGrid.power_balance
#print axioms Collatz.RealGrid.power_balance
#check Collatz.RealGrid.raw_eq
#print axioms Collatz.RealGrid.raw_eq
#check Collatz.RealGrid.test_round
#print axioms Collatz.RealGrid.test_round
#check Collatz.RealGrid.zero_raw
#print axioms Collatz.RealGrid.zero_raw
#check Collatz.RealMarks.Schedule.cost_le
#print axioms Collatz.RealMarks.Schedule.cost_le
#check Collatz.RealMarks.Schedule.paid
#print axioms Collatz.RealMarks.Schedule.paid
#check Collatz.RealMarks.Schedule.valid
#print axioms Collatz.RealMarks.Schedule.valid
#check Collatz.RealMarks.formula
#print axioms Collatz.RealMarks.formula
#check Collatz.RealMarks.price_sum
#print axioms Collatz.RealMarks.price_sum
#check Collatz.RealMarks.read_letter
#print axioms Collatz.RealMarks.read_letter
#check Collatz.RealMarks.residual
#print axioms Collatz.RealMarks.residual
#check Collatz.RealMarks.start_round
#print axioms Collatz.RealMarks.start_round
#check Collatz.RealMarks.weight_nn
#print axioms Collatz.RealMarks.weight_nn
#check Collatz.RealWindow.Event.unique
#print axioms Collatz.RealWindow.Event.unique
#check Collatz.RealWindow.alarm_exists
#print axioms Collatz.RealWindow.alarm_exists
#check Collatz.RealWindow.candidate
#print axioms Collatz.RealWindow.candidate
#check Collatz.RealWindow.cost_bound
#print axioms Collatz.RealWindow.cost_bound
#check Collatz.RealWindow.crop_mean
#print axioms Collatz.RealWindow.crop_mean
#check Collatz.RealWindow.cross_sum
#print axioms Collatz.RealWindow.cross_sum
#check Collatz.RealWindow.drift_bound
#print axioms Collatz.RealWindow.drift_bound
#check Collatz.RealWindow.entry_mean
#print axioms Collatz.RealWindow.entry_mean
#check Collatz.RealWindow.entry_nn
#print axioms Collatz.RealWindow.entry_nn
#check Collatz.RealWindow.event_initial
#print axioms Collatz.RealWindow.event_initial
#check Collatz.RealWindow.futureCost_pos
#print axioms Collatz.RealWindow.futureCost_pos
#check Collatz.RealWindow.future_eq
#print axioms Collatz.RealWindow.future_eq
#check Collatz.RealWindow.goal_bound
#print axioms Collatz.RealWindow.goal_bound
#check Collatz.RealWindow.goal_exp
#print axioms Collatz.RealWindow.goal_exp
#check Collatz.RealWindow.goal_mono
#print axioms Collatz.RealWindow.goal_mono
#check Collatz.RealWindow.hit_mean
#print axioms Collatz.RealWindow.hit_mean
#check Collatz.RealWindow.hit_nn
#print axioms Collatz.RealWindow.hit_nn
#check Collatz.RealWindow.hit_prefix
#print axioms Collatz.RealWindow.hit_prefix
#check Collatz.RealWindow.lower
#print axioms Collatz.RealWindow.lower
#check Collatz.RealWindow.mark_bound
#print axioms Collatz.RealWindow.mark_bound
#check Collatz.RealWindow.mark_height
#print axioms Collatz.RealWindow.mark_height
#check Collatz.RealWindow.mark_le
#print axioms Collatz.RealWindow.mark_le
#check Collatz.RealWindow.mark_lt
#print axioms Collatz.RealWindow.mark_lt
#check Collatz.RealWindow.mark_mono
#print axioms Collatz.RealWindow.mark_mono
#check Collatz.RealWindow.mark_zero
#print axioms Collatz.RealWindow.mark_zero
#check Collatz.RealWindow.one_future
#print axioms Collatz.RealWindow.one_future
#check Collatz.RealWindow.prior
#print axioms Collatz.RealWindow.prior
#check Collatz.RealWindow.ratio_bound
#print axioms Collatz.RealWindow.ratio_bound
#check Collatz.RealWindow.reached
#print axioms Collatz.RealWindow.reached
#check Collatz.RealWindow.schedule
#print axioms Collatz.RealWindow.schedule
#check Collatz.RealWindow.slowFactor_pos
#print axioms Collatz.RealWindow.slowFactor_pos
#check Collatz.RealWindow.slow_below
#print axioms Collatz.RealWindow.slow_below
#check Collatz.RealWindow.slow_bound
#print axioms Collatz.RealWindow.slow_bound
#check Collatz.RealWindow.test_nn
#print axioms Collatz.RealWindow.test_nn
#check Collatz.RealWindow.test_ok
#print axioms Collatz.RealWindow.test_ok
#check Collatz.RealWindow.total_ge
#print axioms Collatz.RealWindow.total_ge
#check Collatz.RealWindow.total_nn
#print axioms Collatz.RealWindow.total_nn
#check Collatz.RealWindow.upper
#print axioms Collatz.RealWindow.upper
