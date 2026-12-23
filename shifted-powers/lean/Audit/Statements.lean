module

import Collatz

/-!
# Auxiliary results in the paper

Read together with `Audit/Main.lean`. The entries follow the order of the paper.
-/

-- 2.1  thm:law  Finite parity law
#check Collatz.Powers.word_distribution
#print axioms Collatz.Powers.word_distribution
#check Collatz.Powers.contribution
#print axioms Collatz.Powers.contribution
#check Collatz.Powers.cutoff
#print axioms Collatz.Powers.cutoff
#check Collatz.Powers.cutoff_iff
#print axioms Collatz.Powers.cutoff_iff

-- 2.2  lem:offset  The affine offset
#check Collatz.affine
#print axioms Collatz.affine
#check Collatz.offset_bound
#print axioms Collatz.offset_bound
#check Collatz.sign_test
#print axioms Collatz.sign_test

-- 2.3  cor:actual  The two events
#check Collatz.Powers.shifted_sign
#print axioms Collatz.Powers.shifted_sign
#check Collatz.Powers.actual_survival
#print axioms Collatz.Powers.actual_survival
#check Collatz.Powers.actual_endpoint
#print axioms Collatz.Powers.actual_endpoint
#check Collatz.Powers.Safe.high
#print axioms Collatz.Powers.Safe.high
#check Collatz.Local.Starts.growth
#print axioms Collatz.Local.Starts.growth
#check Collatz.Local.Starts.large
#print axioms Collatz.Local.Starts.large

-- 2.4  lem:parity  Parity correspondence
#check Collatz.bits_iff
#print axioms Collatz.bits_iff
#check Collatz.parity_bijective
#print axioms Collatz.parity_bijective
#check Collatz.Local.word_iff
#print axioms Collatz.Local.word_iff
#check Collatz.Local.twice_step
#print axioms Collatz.Local.twice_step
#check Collatz.Local.step_nat
#print axioms Collatz.Local.step_nat
#check Collatz.Local.parity_prefix
#print axioms Collatz.Local.parity_prefix
#check Collatz.Local.parity_infinite
#print axioms Collatz.Local.parity_infinite
#check Collatz.Local.parity_shift
#print axioms Collatz.Local.parity_shift
#check Collatz.Local.tails_bijective
#print axioms Collatz.Local.tails_bijective
#check Collatz.Local.suffix_sum
#print axioms Collatz.Local.suffix_sum

-- 2.5  lem:power  Precision on one progression
#check Collatz.Powers.forced_divisibility
#print axioms Collatz.Powers.forced_divisibility
#check Collatz.Powers.afterZeros_exact
#print axioms Collatz.Powers.afterZeros_exact
#check Collatz.Powers.afterZeros_iff
#print axioms Collatz.Powers.afterZeros_iff
#check Collatz.Powers.progression_precision
#print axioms Collatz.Powers.progression_precision

-- 2.6  lem:prefix  The forced prefix
#check Collatz.Powers.after_ones
#print axioms Collatz.Powers.after_ones
#check Collatz.Powers.shell_odd
#print axioms Collatz.Powers.shell_odd
#check Collatz.Powers.shell_even
#print axioms Collatz.Powers.shell_even
#check Collatz.Powers.after_prefix
#print axioms Collatz.Powers.after_prefix
#check Collatz.Powers.shell_word
#print axioms Collatz.Powers.shell_word

-- 2.7  lem:uniform  Uniformity on a block of odd inputs
#check Collatz.Powers.odd_uniform
#print axioms Collatz.Powers.odd_uniform

-- 2.8  lem:sum  Partition of the parameter block
#check Collatz.Powers.split_block
#print axioms Collatz.Powers.split_block
#check Collatz.Powers.shell_sum
#print axioms Collatz.Powers.shell_sum
#check Collatz.Powers.tail_sum
#print axioms Collatz.Powers.tail_sum
#check Collatz.SquareProfile.layer_exact
#print axioms Collatz.SquareProfile.layer_exact
#check Collatz.SquareProfile.layer_size
#print axioms Collatz.SquareProfile.layer_size

-- 2.9  cor:probability  Counts
#check Collatz.Powers.event_law
#print axioms Collatz.Powers.event_law
#check Collatz.Powers.pure_count
#print axioms Collatz.Powers.pure_count
#check Collatz.Powers.survival_event
#print axioms Collatz.Powers.survival_event
#check Collatz.Powers.endpoint_event
#print axioms Collatz.Powers.endpoint_event
#check Collatz.Powers.count_bounds
#print axioms Collatz.Powers.count_bounds

-- 2.10  cor:probabilities  Probabilities
#check Collatz.Powers.probability_law
#print axioms Collatz.Powers.probability_law
#check Collatz.Powers.survival_law
#print axioms Collatz.Powers.survival_law
#check Collatz.Powers.endpoint_law
#print axioms Collatz.Powers.endpoint_law
#check Collatz.Powers.probability_bounds
#print axioms Collatz.Powers.probability_bounds
#check Collatz.Powers.conditional_ratio
#print axioms Collatz.Powers.conditional_ratio

-- 2.11  prop:recursion  Free suffix recursion
#check Collatz.Powers.ones_fill
#print axioms Collatz.Powers.ones_fill
#check Collatz.Powers.paths_count
#print axioms Collatz.Powers.paths_count
#check Collatz.Powers.branch_count
#print axioms Collatz.Powers.branch_count

-- 2.12  cor:tally  Computing both numerators
#check Collatz.Powers.valid_safe
#print axioms Collatz.Powers.valid_safe
#check Collatz.Powers.valid_high
#print axioms Collatz.Powers.valid_high
#check Collatz.Powers.compute_survival
#print axioms Collatz.Powers.compute_survival
#check Collatz.Powers.compute_endpoint
#print axioms Collatz.Powers.compute_endpoint

-- 2.13  prop:sample  A finite sample
#check Collatz.Powers.block_card
#print axioms Collatz.Powers.block_card
#check Collatz.Powers.sample_fourteen
#print axioms Collatz.Powers.sample_fourteen
#check Collatz.Powers.contributions_sum
#print axioms Collatz.Powers.contributions_sum
#check Collatz.Powers.square_contributions
#print axioms Collatz.Powers.square_contributions

-- 3.1  lem:tilt  Two choices of bias
#check Collatz.Rates.scale_bounds
#print axioms Collatz.Rates.scale_bounds
#check Collatz.Rates.J_square
#print axioms Collatz.Rates.J_square
#check Collatz.Rates.J_higher
#print axioms Collatz.Rates.J_higher
#check Collatz.Rates.geometric_square
#print axioms Collatz.Rates.geometric_square
#check Collatz.Rates.flat_higher
#print axioms Collatz.Rates.flat_higher
#check Collatz.Rates.qd_lt_slope
#print axioms Collatz.Rates.qd_lt_slope

-- 3.2  lem:cut  Cutoff
#check Collatz.Rates.truncated
#print axioms Collatz.Rates.truncated
#check Collatz.Rates.stop_le
#print axioms Collatz.Rates.stop_le
#check Collatz.Rates.omitted_scale
#print axioms Collatz.Rates.omitted_scale

-- 3.3  lem:measure  Layer identity
#check Collatz.Rates.measure_change
#print axioms Collatz.Rates.measure_change
#check Collatz.Rates.tilted_word
#print axioms Collatz.Rates.tilted_word
#check Collatz.Rates.part_sum
#print axioms Collatz.Rates.part_sum

-- 3.4  lem:join  The join
#check Collatz.Rates.finish_pos
#print axioms Collatz.Rates.finish_pos
#check Collatz.Rates.finish_le
#print axioms Collatz.Rates.finish_le
#check Collatz.Rates.end_height
#print axioms Collatz.Rates.end_height
#check Collatz.Rates.safe_suffix
#print axioms Collatz.Rates.safe_suffix
#check Collatz.Rates.slice_forward
#print axioms Collatz.Rates.slice_forward
#check Collatz.Rates.slice_reverse
#print axioms Collatz.Rates.slice_reverse

-- 3.5  lem:moments  Discrete integration by parts
#check Collatz.Rates.stein
#print axioms Collatz.Rates.stein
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

-- 3.6  lem:atom  Local mass
#check Collatz.Rates.atom_upper
#print axioms Collatz.Rates.atom_upper
#check Collatz.Rates.atom_lower
#print axioms Collatz.Rates.atom_lower

-- 3.7  lem:one  One barrier
#check Collatz.Rates.stay_upper
#print axioms Collatz.Rates.stay_upper

-- 3.8  lem:ballot  Constrained endpoint
#check Collatz.Rates.ballot
#print axioms Collatz.Rates.ballot

-- 3.9  lem:rot  Number of good starting indices
#check Collatz.Rates.good_indices
#print axioms Collatz.Rates.good_indices
#check Collatz.Rates.good_rotations
#print axioms Collatz.Rates.good_rotations
#check Collatz.Rates.rotation_bound
#print axioms Collatz.Rates.rotation_bound

-- 3.10  lem:geom  Geometric weights
#check Collatz.Rates.geom_bound
#print axioms Collatz.Rates.geom_bound
#check Collatz.Rates.geom_term
#print axioms Collatz.Rates.geom_term

-- 3.11  prop:squp  Square upper bounds
#check Collatz.Rates.square_survival_upper
#print axioms Collatz.Rates.square_survival_upper
#check Collatz.Rates.square_endpoint_upper
#print axioms Collatz.Rates.square_endpoint_upper

-- 3.12  prop:sqlo  A common lower layer
#check Collatz.Rates.Ready
#print axioms Collatz.Rates.Ready
#check Collatz.Rates.square_survival_lower
#print axioms Collatz.Rates.square_survival_lower
#check Collatz.Rates.square_endpoint_lower
#print axioms Collatz.Rates.square_endpoint_lower
#check Collatz.Rates.ready_eventually
#print axioms Collatz.Rates.ready_eventually

-- 3.13  lem:waiting  Waiting for a zero
#check Collatz.Rates.waiting
#print axioms Collatz.Rates.waiting
#check Collatz.Rates.waiting_upper
#print axioms Collatz.Rates.waiting_upper
#check Collatz.Rates.waiting_lower
#print axioms Collatz.Rates.waiting_lower
#check Collatz.Rates.hit_pad
#print axioms Collatz.Rates.hit_pad

-- 3.14  prop:hiup  Higher-degree upper bound
#check Collatz.Rates.higher_endpoint_upper
#print axioms Collatz.Rates.higher_endpoint_upper

-- 3.15  lem:window  A window of lengths
#check Collatz.Rates.Window
#print axioms Collatz.Rates.Window
#check Collatz.Rates.window_exists
#print axioms Collatz.Rates.window_exists
#check Collatz.Rates.windows_eventually
#print axioms Collatz.Rates.windows_eventually

-- 3.16  lem:padding  Rounding the lengths
#check Collatz.Rates.Window.padding
#print axioms Collatz.Rates.Window.padding
#check Collatz.Rates.layers_lower
#print axioms Collatz.Rates.layers_lower

-- 3.17  prop:hilo  Higher-degree lower bound
#check Collatz.Rates.higher_survival_lower
#print axioms Collatz.Rates.higher_survival_lower
#check Collatz.Rates.hiLower
#print axioms Collatz.Rates.hiLower

-- 4.1  lem:marked  A marked step
#check Collatz.Bridge.Line.ladder
#print axioms Collatz.Bridge.Line.ladder
#check Collatz.Bridge.Line.marked_identity
#print axioms Collatz.Bridge.Line.marked_identity

-- 4.2  lem:stirling  Local mass at a bounded displacement
#check Collatz.Bridge.Line.local_limit
#print axioms Collatz.Bridge.Line.local_limit
#check Collatz.Bridge.Line.regular_standard
#print axioms Collatz.Bridge.Line.regular_standard
#check Collatz.Bridge.Line.Regular.flip
#print axioms Collatz.Bridge.Line.Regular.flip

-- 4.3  lem:positive  One positive end
#check Collatz.Bridge.Line.positive
#print axioms Collatz.Bridge.Line.positive
#check Collatz.Bridge.Line.positive_rt
#print axioms Collatz.Bridge.Line.positive_rt
#check Collatz.Bridge.Line.renewal_bounds
#print axioms Collatz.Bridge.Line.renewal_bounds

-- 4.4  thm:bridge  A bounded bridge
#check Collatz.Bridge.Line.no_tie
#print axioms Collatz.Bridge.Line.no_tie
#check Collatz.Bridge.Line.product_partition
#print axioms Collatz.Bridge.Line.product_partition
#check Collatz.Bridge.Line.bounded_bridge
#print axioms Collatz.Bridge.Line.bounded_bridge
#check Collatz.Bridge.Line.slope_bridge
#print axioms Collatz.Bridge.Line.slope_bridge

-- 4.5  lem:squaretail  Large valuations for squares
#check Collatz.SquareProfile.joint_upper
#print axioms Collatz.SquareProfile.joint_upper
#check Collatz.SquareProfile.omitted_bound
#print axioms Collatz.SquareProfile.omitted_bound

-- 5.1  lem:movingbin  Moving binomial mass
#check Collatz.Fluctuations.moving_binomial
#print axioms Collatz.Fluctuations.moving_binomial
#check Collatz.Fluctuations.atom_gaussian
#print axioms Collatz.Fluctuations.atom_gaussian

-- 5.2  lem:mesh  Normal approximation on a lattice
#check Collatz.Fluctuations.mesh_of_growth
#print axioms Collatz.Fluctuations.mesh_of_growth
#check Collatz.Fluctuations.hist_integral
#print axioms Collatz.Fluctuations.hist_integral
#check Collatz.Fluctuations.hist_error
#print axioms Collatz.Fluctuations.hist_error
#check Collatz.Fluctuations.Mesh.test
#print axioms Collatz.Fluctuations.Mesh.test
#check Collatz.Fluctuations.Mesh.tail
#print axioms Collatz.Fluctuations.Mesh.tail
#check Collatz.Fluctuations.Mesh.absolute
#print axioms Collatz.Fluctuations.Mesh.absolute
#check Collatz.Fluctuations.grid_total
#print axioms Collatz.Fluctuations.grid_total
#check Collatz.Fluctuations.grid_tail
#print axioms Collatz.Fluctuations.grid_tail

-- 5.3  lem:lengths  Lengths at a given endpoint
#check Collatz.Fluctuations.Target
#print axioms Collatz.Fluctuations.Target
#check Collatz.Fluctuations.target_of_bounded
#print axioms Collatz.Fluctuations.target_of_bounded
#check Collatz.Fluctuations.length_limit
#print axioms Collatz.Fluctuations.length_limit
#check Collatz.Fluctuations.log_window
#print axioms Collatz.Fluctuations.log_window
#check Collatz.Fluctuations.spread_sq
#print axioms Collatz.Fluctuations.spread_sq

-- 5.4  lem:reverse  A uniform reverse estimate
#check Collatz.Reversal.psi_limit
#print axioms Collatz.Reversal.psi_limit
#check Collatz.Reversal.uniform_error
#print axioms Collatz.Reversal.uniform_error
#check Collatz.Reversal.safe_mass
#print axioms Collatz.Reversal.safe_mass
#check Collatz.Reversal.fixed_excess
#print axioms Collatz.Reversal.fixed_excess
#check Collatz.Oscillation.below_law
#print axioms Collatz.Oscillation.below_law
#check Collatz.Oscillation.late_crossing
#print axioms Collatz.Oscillation.late_crossing
#check Collatz.Oscillation.peak_attained
#print axioms Collatz.Oscillation.peak_attained
#check Collatz.Oscillation.maximum_cdf
#print axioms Collatz.Oscillation.maximum_cdf

-- 6.1  lem:condition  Conditioning and marginals
#check Collatz.SquareProfile.normalization_gap
#print axioms Collatz.SquareProfile.normalization_gap
#check Collatz.SquareProfile.first_gap
#print axioms Collatz.SquareProfile.first_gap
#check Collatz.SquareProfile.second_gap
#print axioms Collatz.SquareProfile.second_gap
#check Collatz.SquareProfile.independence_gap
#print axioms Collatz.SquareProfile.independence_gap

-- 7.1  prop:minusword  A second exact parity law
#check Collatz.Powers.Second.word_eq
#print axioms Collatz.Powers.Second.word_eq
#check Collatz.Powers.Second.prefix_count
#print axioms Collatz.Powers.Second.prefix_count
#check Collatz.Powers.Second.suffix_uniform
#print axioms Collatz.Powers.Second.suffix_uniform
#check Collatz.Powers.Second.word_distribution
#print axioms Collatz.Powers.Second.word_distribution
#check Collatz.Powers.Second.counted_meeting
#print axioms Collatz.Powers.Second.counted_meeting
#check Collatz.Powers.Second.actual_survival
#print axioms Collatz.Powers.Second.actual_survival
#check Collatz.Powers.Second.actual_endpoint
#print axioms Collatz.Powers.Second.actual_endpoint

-- 7.2  cor:minuscount  One recursion for the second shift
#check Collatz.Powers.Second.even_fails
#print axioms Collatz.Powers.Second.even_fails
#check Collatz.Powers.Second.survival_paths
#print axioms Collatz.Powers.Second.survival_paths
#check Collatz.Powers.Second.sample_fourteen
#print axioms Collatz.Powers.Second.sample_fourteen

-- 7.3  lem:comparison  Endpoint comparison at finite time
#check Collatz.ShiftComparison.layer_equal
#print axioms Collatz.ShiftComparison.layer_equal
#check Collatz.ShiftComparison.threshold_layer
#print axioms Collatz.ShiftComparison.threshold_layer
#check Collatz.ShiftComparison.odd_block
#print axioms Collatz.ShiftComparison.odd_block
#check Collatz.ShiftComparison.exact_endpoint
#print axioms Collatz.ShiftComparison.exact_endpoint

-- 7.4  lem:fixed  A fixed prefix
#check Collatz.FixedPrefix.word_endpoint
#print axioms Collatz.FixedPrefix.word_endpoint
#check Collatz.FixedPrefix.word_survival
#print axioms Collatz.FixedPrefix.word_survival
#check Collatz.FixedPrefix.nonviable
#print axioms Collatz.FixedPrefix.nonviable
#check Collatz.FixedPrefix.fixed_total
#print axioms Collatz.FixedPrefix.fixed_total
#check Collatz.Local.prefix_test
#print axioms Collatz.Local.prefix_test
#check Collatz.Local.Zoom.mass_eq
#print axioms Collatz.Local.Zoom.mass_eq

-- 8.2  lem:local  Parameter balls
#check Collatz.Local.critical_finite
#print axioms Collatz.Local.critical_finite
#check Collatz.Local.parameter_balls
#print axioms Collatz.Local.parameter_balls
#check Collatz.Local.partition_exists
#print axioms Collatz.Local.partition_exists
#check Collatz.Local.shell_subballs
#print axioms Collatz.Local.shell_subballs
#check Collatz.Local.valuation_mass
#print axioms Collatz.Local.valuation_mass
#check Collatz.Local.cyl_mass
#print axioms Collatz.Local.cyl_mass
#check Collatz.Local.critical_null
#print axioms Collatz.Local.critical_null
#check Collatz.Local.charts
#print axioms Collatz.Local.charts
#check Collatz.Local.Charts.prefix
#print axioms Collatz.Local.Charts.prefix
#check Collatz.Local.Zoom.image
#print axioms Collatz.Local.Zoom.image
#check Collatz.Local.Zoom.haar
#print axioms Collatz.Local.Zoom.haar
#check Collatz.Local.Zoom.extend
#print axioms Collatz.Local.Zoom.extend
#check Collatz.Local.local_factor
#print axioms Collatz.Local.local_factor
#check Collatz.Local.critical_iff
#print axioms Collatz.Local.critical_iff
#check Collatz.Local.Zoom.pushforward
#print axioms Collatz.Local.Zoom.pushforward

-- 8.4  prop:optimizer  Computing the critical rate
#check Collatz.CriticalRate.regular_minimum
#print axioms Collatz.CriticalRate.regular_minimum
#check Collatz.CriticalRate.choose_bias
#print axioms Collatz.CriticalRate.choose_bias
#check Collatz.CriticalRate.improved_minimum
#print axioms Collatz.CriticalRate.improved_minimum
#check Collatz.CriticalRate.optimal_share
#print axioms Collatz.CriticalRate.optimal_share
#check Collatz.CriticalRate.share_range
#print axioms Collatz.CriticalRate.share_range
#check Collatz.CriticalRate.improvement_iff
#print axioms Collatz.CriticalRate.improvement_iff
#check Collatz.Local.Frequency.lower
#print axioms Collatz.Local.Frequency.lower
#check Collatz.Local.share_at_slope
#print axioms Collatz.Local.share_at_slope
