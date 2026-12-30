module
import CollatzRank

/-! Inspect the definitions and the types alongside verification.md. -/

set_option pp.proofs false

#print CollatzRank.orbit
#print CollatzRank.evenCount
#print CollatzRank.scale3
#print CollatzRank.table
#print CollatzRank.powerWord
#print CollatzRank.oddCount
#print CollatzRank.oddStep
#print CollatzRank.oddDate
#print CollatzRank.hankel
#print CollatzRank.wordRank
#print CollatzRank.centralRank
#print CollatzRank.stateRank
#print CollatzRank.tableRank
#print CollatzRank.minTableRank
#print CollatzRank.bestRank
#print CollatzRank.normRank
#print CollatzRank.observedRank
#print CollatzRank.totalHeight
#print CollatzRank.weight
#print CollatzRank.applyAt
#print CollatzRank.act
#print CollatzRank.forward
#print CollatzRank.recPoly
#print CollatzRank.LeastFilter
#print CollatzRank.Relation
#print CollatzRank.quadLength
#print CollatzRank.tailAt
#print CollatzRank.FirstReturn
#print CollatzRank.PeriodFrom
#print CollatzRank.OrbitPeriodic
#print CollatzRank.ValidScale
#print CollatzRank.ReadsPeriods
#print CollatzRank.Orders
#print CollatzRank.periodFactor
#print CollatzRank.periodCheck
#print CollatzRank.stripPrimes
#print CollatzRank.readReturn
#print CollatzRank.orderBound
#print CollatzRank.ReturnData
#print CollatzRank.Recovery
#print CollatzRank.Observations
#print CollatzRank.FormalState
#print CollatzRank.FormalTable
#print CollatzRank.cycleEvens
#print CollatzRank.primePart
#print CollatzRank.PairSupport
#print CollatzRank.heavy
#print CollatzRank.DistinctPath
#print CollatzRank.BLS
#print CollatzRank.Blocks.model
#print CollatzRank.Blocks.pulse
#print CollatzRank.Blocks.count
#print CollatzRank.Blocks.cyclePoly
#print CollatzRank.Blocks.common
#print CollatzRank.Blocks.blocks

/- 1.1  Recovery from a finite word -/
-- TeX thm:recovery 29d0c77dee04e181cedbb65bfa96a4bf1a4675ee115f59f2b127403f36c9affe
#check CollatzRank.state_return_data
#check CollatzRank.table_return_data
#check CollatzRank.Recovery.readout
#check CollatzRank.Recovery.permanent
#check CollatzRank.FirstReturn.unique
#check CollatzRank.FirstReturn.before
#check CollatzRank.LeastFilter.permanent
#check CollatzRank.transient_exact
#check CollatzRank.states_read
#check CollatzRank.table_reads

/- 1.2  Bounds for the period -/
-- TeX thm:deadline 59c2c797cdfdf2e02ec736362bed5ab119e81b2e8174be856b6ba498e5c2d3eb
#check CollatzRank.Recovery.data
#check CollatzRank.period_orders
#check CollatzRank.Orders.universal
#check CollatzRank.Recovery.bound
#check CollatzRank.Recovery.log_period
#check CollatzRank.Orders.bound
#check CollatzRank.log_deadline
#check CollatzRank.cyclotomic_orders
#check CollatzRank.scalar_orders
#check CollatzRank.ReturnData.readReturn_correct
#check CollatzRank.periodCheck_iff
#check CollatzRank.stripPrimes_eq
#check CollatzRank.removable_prime

/- 1.3  Rank gap -/
-- TeX cor:gap 592a9fba6110708d82155591619ba34cb911fb0f63403f9450f6b07be6f6e375
#check CollatzRank.rank_dichotomy
#check CollatzRank.periodic_normRank
#check CollatzRank.strict_rank
#check CollatzRank.rank_threshold

/- 1.4  Sampled states -/
-- TeX thm:sample f845d0ec91561b3b734d697bb703cfe50139fbb417aef38fc04e64d38715ae18
#check CollatzRank.sampled_peak
#check CollatzRank.sampled_full_peak
#check CollatzRank.odd_clock

/- 1.5  Weighted parity words -/
-- TeX thm:weighted 0e71d779568af5fbeadec93fb0ac331c8f291f83dd0b486b8f682d986318f4bf
#check CollatzRank.shortcut_peak_height
#check CollatzRank.rank_peak_height
#check CollatzRank.table_short_relation

/- 1.6  Distinct states and total height -/
-- TeX cor:height b580caf927d04bef7523e38d9cd0fa5ee3f0c3eb93559672ce3f521ad7c88dec
#check CollatzRank.sampled_lengths
#check CollatzRank.sampled_total_height
#check CollatzRank.weighted_total_height
#check CollatzRank.sampled_subquadratic
#check CollatzRank.weighted_subquadratic

/- 2.1  Rank profile -/
-- TeX lem:profile 53cfe1b16a363216799dacd256f307d5863e907f4cc01841d4150c43fd122830
#check CollatzRank.wordRank_profile
#check CollatzRank.rank_iff_relation

/- 2.2  Finite and infinite relations -/
-- TeX lem:extension b67734d220dcaeecc6b4eab78543dc13a867967c3a4ec56a1bffb631ff84e4f7
#check CollatzRank.rank_extension
#check CollatzRank.ratPoly_degree
#check CollatzRank.LeastFilter.rank_eq
#check CollatzRank.LeastFilter.permanent
#check CollatzRank.LeastFilter.normalize

/- 2.3  A small integral relation -/
-- TeX lem:box 24000cd79338331b186dee3c6cb1ef568034215684fa2242262da11adf5067c7
#check CollatzRank.small_relation
#check CollatzRank.matrix_short_relation
#check CollatzRank.double_box

/- 2.4  A common determinant ratio -/
-- TeX lem:ratio c1a0a9537fa7958e8c8d714621789d09fca764761a176fddfd073a1a6e01aed0
#check CollatzRank.common_ratio
#check CollatzRank.hankel_transport
#check CollatzRank.LeastFilter.det_ne

/- 3.1  Comparison of the two weighted ranks -/
-- TeX prop:compare 75f9810fcb0d5a4cdce1e70d7652b4afc4aa257f3a6860e0b573e88ca9e1fee1
#check CollatzRank.compare_tables
#check CollatzRank.mode_word

/- 4.1  A bound at the origin -/
-- TeX lem:source bcdda5191e4b57577506c60822c91a775e07982d35ccd242b94bdbf7991f46a7
#check CollatzRank.source_filter
#check CollatzRank.sample_observations
#check CollatzRank.short_multiple
#check CollatzRank.coeffSize_factor

/- 4.2  Duration of a high interval -/
-- TeX lem:duration d8bb17da9d42aff72343886464ba6d9ceca2d39985370dd72e182a3fe50dbac2
#check CollatzRank.high_window_duration
#check CollatzRank.slope_sum_zero
#check CollatzRank.common_filters
#check CollatzRank.det_two_readings
#check CollatzRank.slope_det_bounds
#check CollatzRank.origin_det_bound

/- 5.1  Propagation -/
-- TeX lem:propagate ef01818055b88c099c5612bd40bbd9f02a943e0fd24968061c5865f47d569058
#check CollatzRank.propagation
#check CollatzRank.shift_span
#check CollatzRank.quad_initial
#check CollatzRank.quadLength_add

/- 5.2  Recovery of a weighted word -/
-- TeX prop:table b268400fb644f5cf4cfa888294890d6d25d619f9287877e8c91844069ee46cd5
#check CollatzRank.table_certificate
#check CollatzRank.table_formal
#check CollatzRank.FormalTable.tails
#check CollatzRank.table_match_all
#check CollatzRank.parity_unique

/- 6.1  Three starting positions -/
-- TeX lem:three 8f39f6307ae9934109dff8e1786f51f998265945cf07bdc278a425002269769a
#check CollatzRank.triple_tails
#check CollatzRank.formal_pair

/- 6.2  Recovery of the states -/
-- TeX prop:states efc334831ac38322df4f6ec02a73443b065e90546f0f7865822787e450d796e3
#check CollatzRank.state_certificate
#check CollatzRank.state_formal
#check CollatzRank.formal_repeat
#check CollatzRank.residual_vanish
#check CollatzRank.FormalState.real_of_returns

/- 8.1  Periods of differences -/
-- TeX lem:difference e590603dfdb21083cc2659e8c51cef0de517a63df4786b43d67f316f05b264c8
#check CollatzRank.difference_least_period
#check CollatzRank.first_difference_period
#check CollatzRank.no_mixed_period

/- 8.2  State period -/
-- TeX thm:statecost 18cb441006b35669edf0a4eca3e51f766e1658f5d59c13557edcb5b68c929778
#check CollatzRank.state_period_cost
#check CollatzRank.pair_support
#check CollatzRank.cyclotomic_cover
#check CollatzRank.PairSupport.count
#check CollatzRank.PairSupport.state_bound
#check CollatzRank.PairSupport.log_bound

/- 8.3  Common weighted polynomial -/
-- TeX prop:weightedcycle 5cd4f7ae8db7a18dfd66a7c2e87e97fc77f6d5dfe9a900a656f405d4c3e74ec8
#check CollatzRank.common_table_degree
#check CollatzRank.common_table_filter
#check CollatzRank.coprime_cycle_rank
#check CollatzRank.three_power_degree
#check CollatzRank.weighted_cycle_rank
#check CollatzRank.table_rank_gap

/- 8.4  Reciprocals on one cycle -/
-- TeX lem:sum efe2871670a5f26696c14dcdabc779ff84acc3a5497b9b375e9a45fde10902f7
#check CollatzRank.reciprocal_sum_bound
#check CollatzRank.FirstReturn.distinct_path
#check CollatzRank.FirstReturn.on_cycle
#check CollatzRank.cycle_band
#check CollatzRank.odd_count_moment

/- 8.5  A bound at the weighted degree -/
-- TeX thm:weightedgap dda46e1f95559e6e2aba88ca8d65824fbd90752d1b4077ef871aa8cef3765854
#check CollatzRank.weighted_log_gap
#check CollatzRank.FirstReturn.log_defect
#check CollatzRank.cycle_count
#check CollatzRank.table_rank_gap

/- 8.6  Polynomial bound for weighted words -/
-- TeX cor:polynomial 5c06150d01fb1bba937b3aacce47ab1fa2cc01f574c2b3a5d272cb6e72bbd9b4
#check CollatzRank.weighted_polynomial

/- 9.1  Small ranks from a single branch -/
-- TeX prop:allodd a16504c0340c2fdc998805d4ed139eccd2b4b2b84c03244d673c5a13dceb373c
#check CollatzRank.rank_one_iff
#check CollatzRank.division_prefix
#check CollatzRank.dyadic_first_return
#check CollatzRank.arbitrarily_late_at_rank_one
#check CollatzRank.all_odd_exact
#check CollatzRank.all_odd_example
#check CollatzRank.all_odd_formula
#check CollatzRank.all_odd_step

/- 9.2  A delayed increase in rank -/
-- TeX thm:barrier a954c2f04a4884ed89f5ae9a7fb217bbc06e574e90b5ad7a806fedca683d5d48
#check CollatzRank.Blocks.quadratic_barrier
#check CollatzRank.Blocks.model_least
#check CollatzRank.matched_kernel
#check CollatzRank.rank_jump
#check CollatzRank.realize_parities
#check CollatzRank.Blocks.no_short_threshold

/- Worked example in Sections 1 and 7. -/
#check CollatzRank.three_samples
#check CollatzRank.three_return
#check CollatzRank.three_states
#check CollatzRank.three_tables
#check CollatzRank.three_tests
#check CollatzRank.transient_det
#check CollatzRank.six_det
#check CollatzRank.six_rank
