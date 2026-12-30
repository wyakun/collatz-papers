module
import CollatzRank

/-! Axiom reports for every entry in the verification index, in order
of first appearance. The module-wide check is in Closure.lean. -/

/- 1.1  Recovery from a finite word -/
#print axioms CollatzRank.state_return_data
#print axioms CollatzRank.table_return_data
#print axioms CollatzRank.Recovery.readout
#print axioms CollatzRank.Recovery.permanent
#print axioms CollatzRank.FirstReturn.unique
#print axioms CollatzRank.FirstReturn.before
#print axioms CollatzRank.LeastFilter.permanent
#print axioms CollatzRank.transient_exact
#print axioms CollatzRank.states_read
#print axioms CollatzRank.table_reads

/- 1.2  Bounds for the period -/
#print axioms CollatzRank.Recovery.data
#print axioms CollatzRank.period_orders
#print axioms CollatzRank.Orders.universal
#print axioms CollatzRank.Recovery.bound
#print axioms CollatzRank.Recovery.log_period
#print axioms CollatzRank.Orders.bound
#print axioms CollatzRank.log_deadline
#print axioms CollatzRank.cyclotomic_orders
#print axioms CollatzRank.scalar_orders
#print axioms CollatzRank.ReturnData.readReturn_correct
#print axioms CollatzRank.periodCheck_iff
#print axioms CollatzRank.stripPrimes_eq
#print axioms CollatzRank.removable_prime

/- 1.3  Rank gap -/
#print axioms CollatzRank.rank_dichotomy
#print axioms CollatzRank.periodic_normRank
#print axioms CollatzRank.strict_rank
#print axioms CollatzRank.rank_threshold

/- 1.4  Sampled states -/
#print axioms CollatzRank.sampled_peak
#print axioms CollatzRank.sampled_full_peak
#print axioms CollatzRank.odd_clock

/- 1.5  Weighted parity words -/
#print axioms CollatzRank.shortcut_peak_height
#print axioms CollatzRank.rank_peak_height
#print axioms CollatzRank.table_short_relation

/- 1.6  Distinct states and total height -/
#print axioms CollatzRank.sampled_lengths
#print axioms CollatzRank.sampled_total_height
#print axioms CollatzRank.weighted_total_height
#print axioms CollatzRank.sampled_subquadratic
#print axioms CollatzRank.weighted_subquadratic

/- 2.1  Rank profile -/
#print axioms CollatzRank.wordRank_profile
#print axioms CollatzRank.rank_iff_relation

/- 2.2  Finite and infinite relations -/
#print axioms CollatzRank.rank_extension
#print axioms CollatzRank.ratPoly_degree
#print axioms CollatzRank.LeastFilter.rank_eq
#print axioms CollatzRank.LeastFilter.normalize

/- 2.3  A small integral relation -/
#print axioms CollatzRank.small_relation
#print axioms CollatzRank.matrix_short_relation
#print axioms CollatzRank.double_box

/- 2.4  A common determinant ratio -/
#print axioms CollatzRank.common_ratio
#print axioms CollatzRank.hankel_transport
#print axioms CollatzRank.LeastFilter.det_ne

/- 3.1  Comparison of the two weighted ranks -/
#print axioms CollatzRank.compare_tables
#print axioms CollatzRank.mode_word

/- 4.1  A bound at the origin -/
#print axioms CollatzRank.source_filter
#print axioms CollatzRank.sample_observations
#print axioms CollatzRank.short_multiple
#print axioms CollatzRank.coeffSize_factor

/- 4.2  Duration of a high interval -/
#print axioms CollatzRank.high_window_duration
#print axioms CollatzRank.slope_sum_zero
#print axioms CollatzRank.common_filters
#print axioms CollatzRank.det_two_readings
#print axioms CollatzRank.slope_det_bounds
#print axioms CollatzRank.origin_det_bound

/- 5.1  Propagation -/
#print axioms CollatzRank.propagation
#print axioms CollatzRank.shift_span
#print axioms CollatzRank.quad_initial
#print axioms CollatzRank.quadLength_add

/- 5.2  Recovery of a weighted word -/
#print axioms CollatzRank.table_certificate
#print axioms CollatzRank.table_formal
#print axioms CollatzRank.FormalTable.tails
#print axioms CollatzRank.table_match_all
#print axioms CollatzRank.parity_unique

/- 6.1  Three starting positions -/
#print axioms CollatzRank.triple_tails
#print axioms CollatzRank.formal_pair

/- 6.2  Recovery of the states -/
#print axioms CollatzRank.state_certificate
#print axioms CollatzRank.state_formal
#print axioms CollatzRank.formal_repeat
#print axioms CollatzRank.residual_vanish
#print axioms CollatzRank.FormalState.real_of_returns

/- 8.1  Periods of differences -/
#print axioms CollatzRank.difference_least_period
#print axioms CollatzRank.first_difference_period
#print axioms CollatzRank.no_mixed_period

/- 8.2  State period -/
#print axioms CollatzRank.state_period_cost
#print axioms CollatzRank.pair_support
#print axioms CollatzRank.cyclotomic_cover
#print axioms CollatzRank.PairSupport.count
#print axioms CollatzRank.PairSupport.state_bound
#print axioms CollatzRank.PairSupport.log_bound

/- 8.3  Common weighted polynomial -/
#print axioms CollatzRank.common_table_degree
#print axioms CollatzRank.common_table_filter
#print axioms CollatzRank.coprime_cycle_rank
#print axioms CollatzRank.three_power_degree
#print axioms CollatzRank.weighted_cycle_rank
#print axioms CollatzRank.table_rank_gap

/- 8.4  Reciprocals on one cycle -/
#print axioms CollatzRank.reciprocal_sum_bound
#print axioms CollatzRank.FirstReturn.distinct_path
#print axioms CollatzRank.FirstReturn.on_cycle
#print axioms CollatzRank.cycle_band
#print axioms CollatzRank.odd_count_moment

/- 8.5  A bound at the weighted degree -/
#print axioms CollatzRank.weighted_log_gap
#print axioms CollatzRank.FirstReturn.log_defect
#print axioms CollatzRank.cycle_count

/- 8.6  Polynomial bound for weighted words -/
#print axioms CollatzRank.weighted_polynomial

/- 9.1  Small ranks from a single branch -/
#print axioms CollatzRank.rank_one_iff
#print axioms CollatzRank.division_prefix
#print axioms CollatzRank.dyadic_first_return
#print axioms CollatzRank.arbitrarily_late_at_rank_one
#print axioms CollatzRank.all_odd_exact
#print axioms CollatzRank.all_odd_example
#print axioms CollatzRank.all_odd_formula
#print axioms CollatzRank.all_odd_step

/- 9.2  A delayed increase in rank -/
#print axioms CollatzRank.Blocks.quadratic_barrier
#print axioms CollatzRank.Blocks.model_least
#print axioms CollatzRank.matched_kernel
#print axioms CollatzRank.rank_jump
#print axioms CollatzRank.realize_parities
#print axioms CollatzRank.Blocks.no_short_threshold

/- Worked example in Sections 1 and 7. -/
#print axioms CollatzRank.three_samples
#print axioms CollatzRank.three_return
#print axioms CollatzRank.three_states
#print axioms CollatzRank.three_tables
#print axioms CollatzRank.three_tests
#print axioms CollatzRank.transient_det
#print axioms CollatzRank.six_det
#print axioms CollatzRank.six_rank
