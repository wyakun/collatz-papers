import Crossings

/-! Read the types and the definitions of the predicates used in the paper.
Closure.lean tests the two input formulas and outer premise profiles separately. -/


-- 1.1   Finite windows and the two uniform counts
#check Crossings.Finite.finite_trajectories_endpoint
#print axioms Crossings.Finite.finite_trajectories_endpoint
#check Crossings.Finite.finite_trajectories
#print axioms Crossings.Finite.finite_trajectories
#check Crossings.Finite.bounded_power
#print axioms Crossings.Finite.bounded_power
#check Crossings.Finite.shifted_power
#print axioms Crossings.Finite.shifted_power
#check Crossings.Finite.power_examples
#print axioms Crossings.Finite.power_examples
#check Crossings.Finite.shortfinite
#print axioms Crossings.Finite.shortfinite
#check Crossings.Geometry.Window.lawful
#print axioms Crossings.Geometry.Window.lawful
#check Crossings.Geometry.Window.boundedLaw
#print axioms Crossings.Geometry.Window.boundedLaw
#check Crossings.Geometry.Window.shiftedLaw
#print axioms Crossings.Geometry.Window.shiftedLaw
#check Crossings.Finite.bad_iff_equation
#print axioms Crossings.Finite.bad_iff_equation
#check Crossings.Finite.robust_equations
#print axioms Crossings.Finite.robust_equations
#check Crossings.Finite.minimum_budget
#print axioms Crossings.Finite.minimum_budget
#check Crossings.Finite.noisy_bracket
#print axioms Crossings.Finite.noisy_bracket
#check Crossings.Finite.hits_odd
#print axioms Crossings.Finite.hits_odd
#check Crossings.Finite.hits_strict
#print axioms Crossings.Finite.hits_strict
#check Crossings.Finite.bad_transfer
#print axioms Crossings.Finite.bad_transfer
#check Crossings.Finite.level_lower
#print axioms Crossings.Finite.level_lower
#check Crossings.Finite.date_lower
#print axioms Crossings.Finite.date_lower
#check Crossings.Finite.shortfinite_of_limits
#print axioms Crossings.Finite.shortfinite_of_limits
#check Crossings.Finite.seven_example
#print axioms Crossings.Finite.seven_example
#check Crossings.Finite.three_quarters
#print axioms Crossings.Finite.three_quarters
#check Crossings.Finite.boundary_test
#print axioms Crossings.Finite.boundary_test

#print Crossings.step
#print Crossings.bits
#print Crossings.gamma
#print Crossings.ratHeight
#print Crossings.Finite.Point
#print Crossings.Finite.shortcut
#print Crossings.Finite.states
#print Crossings.Finite.pairs
#print Crossings.Finite.Format
#print Crossings.Finite.Test
#print Crossings.Finite.Test.admits
#print Crossings.Finite.Bad
#print Crossings.Finite.Equation
#print Crossings.Finite.Equation.poly
#print Crossings.Finite.Tested
#print Crossings.Finite.Pass
#print Crossings.Finite.Moves
#print Crossings.Finite.hits
#print Crossings.Finite.Reaches
#print Crossings.Finite.Robust
#print Crossings.Finite.Levels
#print Crossings.Finite.Dates
#print Crossings.Finite.levelCount
#print Crossings.Finite.dateCount
#print Crossings.Finite.Band
#print Crossings.Finite.bitMin
#print Crossings.Finite.LevelBound
#print Crossings.Finite.DateBound
#print Crossings.Finite.endpointHyp
#print Crossings.Finite.SignedShift
#print Crossings.Finite.shiftHyp
#print Crossings.Finite.boundedHyp
#print Crossings.Finite.starts
#print Crossings.Finite.LimitLaw
#print Crossings.Finite.Lawful
#print Crossings.Finite.DiscountLaw
#print Crossings.Finite.Equation.low
#print Crossings.Finite.Equation.coeff
#print Crossings.Finite.shared
#print Crossings.Finite.gain
#print Crossings.Finite.levels
#print Crossings.Finite.tuples
#print Crossings.Finite.number

-- 2.1   Change of basis over small rational sequences
#check Crossings.Arithmetic.Scale.transport
#print axioms Crossings.Arithmetic.Scale.transport
#check Crossings.External.no_exponential_saving
#print axioms Crossings.External.no_exponential_saving
#check Crossings.Arithmetic.height_formula
#print axioms Crossings.Arithmetic.height_formula
#check Crossings.Arithmetic.product_formula
#print axioms Crossings.Arithmetic.product_formula
#check Crossings.Arithmetic.Scale.fixed
#print axioms Crossings.Arithmetic.Scale.fixed
#check Crossings.Arithmetic.Scale.grid_cost
#print axioms Crossings.Arithmetic.Scale.grid_cost
#check Crossings.Arithmetic.growth_barrier
#print axioms Crossings.Arithmetic.growth_barrier
#check Crossings.Arithmetic.Scale.w_spec
#print axioms Crossings.Arithmetic.Scale.w_spec
#check Crossings.Arithmetic.Scale.closed_small
#print axioms Crossings.Arithmetic.Scale.closed_small
#check Crossings.Arithmetic.Scale.closed_L
#print axioms Crossings.Arithmetic.Scale.closed_L

#print Crossings.External.Place
#print Crossings.External.Forms
#print Crossings.External.localAbs
#print Crossings.External.evalForm
#print Crossings.External.localProduct
#print Crossings.External.supHeight
#print Crossings.External.Schlickewei
#print Crossings.Arithmetic.Ultra
#print Crossings.Arithmetic.Q
#print Crossings.Arithmetic.seq
#print Crossings.Arithmetic.Scale
#print Crossings.Arithmetic.Scale.Bdd
#print Crossings.Arithmetic.Scale.L
#print Crossings.Arithmetic.Scale.small
#print Crossings.Arithmetic.Scale.K
#print Crossings.Arithmetic.Scale.h
#print Crossings.Arithmetic.Scale.w
#print Crossings.Arithmetic.cost
#print Crossings.Arithmetic.Scale.A
#print Crossings.Arithmetic.Growth
#print Crossings.Arithmetic.Scale.Rate
#print Crossings.Arithmetic.Scale.big
#print Crossings.Arithmetic.Scale.little

-- 2.2   Independence and the minimum rule
#check Crossings.Arithmetic.Scale.monomials
#print axioms Crossings.Arithmetic.Scale.monomials
#check Crossings.Arithmetic.Scale.monomial_value
#print axioms Crossings.Arithmetic.Scale.monomial_value
#check Crossings.Arithmetic.absoluteOutside_eq
#print axioms Crossings.Arithmetic.absoluteOutside_eq
#check Crossings.Arithmetic.Scale.SU_iff
#print axioms Crossings.Arithmetic.Scale.SU_iff
#check Crossings.Arithmetic.Scale.sum_weights
#print axioms Crossings.Arithmetic.Scale.sum_weights
#check Crossings.Arithmetic.Scale.SU.balance
#print axioms Crossings.Arithmetic.Scale.SU.balance
#check Crossings.Arithmetic.Scale.SU.criterion
#print axioms Crossings.Arithmetic.Scale.SU.criterion
#check Crossings.Arithmetic.Scale.units_li
#print axioms Crossings.Arithmetic.Scale.units_li
#check Crossings.Arithmetic.Scale.units_min
#print axioms Crossings.Arithmetic.Scale.units_min

#print Crossings.Arithmetic.absoluteOutside
#print Crossings.Arithmetic.lv
#print Crossings.Arithmetic.tail
#print Crossings.Arithmetic.Scale.E
#print Crossings.Arithmetic.Scale.e
#print Crossings.Arithmetic.Scale.SU

-- 2.3   Arbitrary prime exponents
#check Crossings.Arithmetic.Scale.arbitrary_products
#print axioms Crossings.Arithmetic.Scale.arbitrary_products
#check Crossings.Arithmetic.Scale.algebraic_wide
#print axioms Crossings.Arithmetic.Scale.algebraic_wide
#check Crossings.Arithmetic.Scale.unrestricted
#print axioms Crossings.Arithmetic.Scale.unrestricted
#check Crossings.Arithmetic.Scale.ai_wideAll
#print axioms Crossings.Arithmetic.Scale.ai_wideAll
#check Crossings.Arithmetic.Scale.unrestricted_li
#print axioms Crossings.Arithmetic.Scale.unrestricted_li
#check Crossings.Arithmetic.Scale.pwr_iff
#print axioms Crossings.Arithmetic.Scale.pwr_iff
#check Crossings.Arithmetic.Scale.B_iff
#print axioms Crossings.Arithmetic.Scale.B_iff
#check Crossings.Arithmetic.Scale.w_pow
#print axioms Crossings.Arithmetic.Scale.w_pow
#check Crossings.Arithmetic.Scale.algebraic_wideAll
#print axioms Crossings.Arithmetic.Scale.algebraic_wideAll
#check Crossings.Arithmetic.Scale.ai_wide
#print axioms Crossings.Arithmetic.Scale.ai_wide
#check Crossings.Arithmetic.Scale.divide_pure
#print axioms Crossings.Arithmetic.Scale.divide_pure

#print Crossings.Arithmetic.Pr
#print Crossings.Arithmetic.Exp
#print Crossings.Arithmetic.pwr
#print Crossings.Arithmetic.prodRat
#print Crossings.Arithmetic.Pure
#print Crossings.Arithmetic.Scale.BP
#print Crossings.Arithmetic.Scale.B
#print Crossings.Arithmetic.Scale.wide
#print Crossings.Arithmetic.Scale.wideAll

-- 3.1   Integral dependence and conjugate valuations
#check Crossings.Arithmetic.Scale.integral_combination
#print axioms Crossings.Arithmetic.Scale.integral_combination
#check Crossings.Arithmetic.Scale.integral_minpoly
#print axioms Crossings.Arithmetic.Scale.integral_minpoly
#check Crossings.Arithmetic.Scale.integral_conjugate_weight
#print axioms Crossings.Arithmetic.Scale.integral_conjugate_weight
#check Crossings.Arithmetic.Scale.integral
#print axioms Crossings.Arithmetic.Scale.integral
#check Crossings.Arithmetic.Scale.e_inv
#print axioms Crossings.Arithmetic.Scale.e_inv
#check Crossings.Arithmetic.Scale.E_limit
#print axioms Crossings.Arithmetic.Scale.E_limit
#check Crossings.Arithmetic.Scale.basis_bound
#print axioms Crossings.Arithmetic.Scale.basis_bound
#check Crossings.Gap.Data.weightSpace_derivation
#print axioms Crossings.Gap.Data.weightSpace_derivation
#check Crossings.Gap.Data.pivot_basis
#print axioms Crossings.Gap.Data.pivot_basis
#check Crossings.Gap.Data.top_minimum
#print axioms Crossings.Gap.Data.top_minimum
#check Crossings.Gap.Data.base_iff
#print axioms Crossings.Gap.Data.base_iff
#check Crossings.Gap.Data.minpoly_coeff
#print axioms Crossings.Gap.Data.minpoly_coeff
#check Crossings.Gap.Data.conjugate_weight
#print axioms Crossings.Gap.Data.conjugate_weight
#check Crossings.Gap.Data.frame_laurent_iff
#print axioms Crossings.Gap.Data.frame_laurent_iff

#print Crossings.Arithmetic.Scale.O
#print Crossings.Arithmetic.Scale.data
#print Crossings.Gap.Data.weightSpace
#print Crossings.Gap.Data.R
#print Crossings.Gap.Data

-- 3.2   The gap in a fixed finite extension
#check Crossings.Arithmetic.Scale.gap
#print axioms Crossings.Arithmetic.Scale.gap
#check Crossings.Arithmetic.Scale.gap_height
#print axioms Crossings.Arithmetic.Scale.gap_height
#check Crossings.Arithmetic.Scale.small_integral_bases
#print axioms Crossings.Arithmetic.Scale.small_integral_bases
#check Crossings.External.NewtonPuiseux.split_monic
#print axioms Crossings.External.NewtonPuiseux.split_monic
#check Crossings.External.simultaneous_branches
#print axioms Crossings.External.simultaneous_branches
#check Crossings.Gap.Data.jac_clears
#print axioms Crossings.Gap.Data.jac_clears
#check Crossings.Gap.Data.jac_cost
#print axioms Crossings.Gap.Data.jac_cost
#check Crossings.Gap.Data.preserve
#print axioms Crossings.Gap.Data.preserve
#check Crossings.Gap.Data.frame_derivations
#print axioms Crossings.Gap.Data.frame_derivations
#check Crossings.Gap.Data.splitting_chart
#print axioms Crossings.Gap.Data.splitting_chart
#check Crossings.Gap.Data.branches
#print axioms Crossings.Gap.Data.branches
#check Crossings.Gap.Data.branch_trace
#print axioms Crossings.Gap.Data.branch_trace
#check Crossings.TraceData.recover
#print axioms Crossings.TraceData.recover
#check Crossings.Gap.Data.joint_descent
#print axioms Crossings.Gap.Data.joint_descent
#check Crossings.Gap.Data.generator_gap
#print axioms Crossings.Gap.Data.generator_gap
#check Crossings.Gap.Data.gap
#print axioms Crossings.Gap.Data.gap

#print Crossings.External.NewtonPuiseux
#print Crossings.Gap.Data.jac
#print Crossings.Gap.Data.Short
#print Crossings.Gap.Data.integralSpace

-- 4.1   Last crossings, simultaneous independence and maximality
#check Crossings.Geometry.Window.last_crossing_sequences
#print axioms Crossings.Geometry.Window.last_crossing_sequences
#check Crossings.Geometry.Window.measured_levels
#print axioms Crossings.Geometry.Window.measured_levels
#check Crossings.Geometry.Window.last_crossings_result
#print axioms Crossings.Geometry.Window.last_crossings_result
#check Crossings.Geometry.Window.last_either
#print axioms Crossings.Geometry.Window.last_either
#check Crossings.Geometry.Window.pair_maximal
#print axioms Crossings.Geometry.Window.pair_maximal
#check Crossings.Geometry.Window.odd_crossings
#print axioms Crossings.Geometry.Window.odd_crossings
#check Crossings.Geometry.Window.exists_iff
#print axioms Crossings.Geometry.Window.exists_iff
#check Crossings.Geometry.Window.rational_crossings
#print axioms Crossings.Geometry.Window.rational_crossings
#check Crossings.Geometry.Window.removed_rational
#print axioms Crossings.Geometry.Window.removed_rational
#check Crossings.Geometry.Window.survivors_rational
#print axioms Crossings.Geometry.Window.survivors_rational
#check Crossings.Geometry.Window.rational_link
#print axioms Crossings.Geometry.Window.rational_link
#check Crossings.Geometry.Window.robust_observe
#print axioms Crossings.Geometry.Window.robust_observe
#check Crossings.Geometry.Window.change_all
#print axioms Crossings.Geometry.Window.change_all
#check Crossings.Geometry.Window.shadow_word
#print axioms Crossings.Geometry.Window.shadow_word
#check Crossings.Geometry.Window.common_component
#print axioms Crossings.Geometry.Window.common_component
#check Crossings.Geometry.Window.class_card
#print axioms Crossings.Geometry.Window.class_card
#check Crossings.Geometry.Window.shortmass
#print axioms Crossings.Geometry.Window.shortmass
#check Crossings.Geometry.Window.cap_eq_familySup
#print axioms Crossings.Geometry.Window.cap_eq_familySup
#check Crossings.Geometry.Window.combinedMeasure_bounds
#print axioms Crossings.Geometry.Window.combinedMeasure_bounds
#check Crossings.Geometry.Window.last_crossings
#print axioms Crossings.Geometry.Window.last_crossings
#check Crossings.Geometry.Window.dates_dependent
#print axioms Crossings.Geometry.Window.dates_dependent
#check Crossings.Geometry.Window.removed_dependent
#print axioms Crossings.Geometry.Window.removed_dependent
#check Crossings.Geometry.Window.strict_gain
#print axioms Crossings.Geometry.Window.strict_gain
#check Crossings.Geometry.Window.maximal_atomless
#print axioms Crossings.Geometry.Window.maximal_atomless
#check Crossings.Geometry.Window.maximal_volume
#print axioms Crossings.Geometry.Window.maximal_volume
#check Crossings.Geometry.Window.component_constant
#print axioms Crossings.Geometry.Window.component_constant
#check Crossings.Geometry.Window.chart_all_dates
#print axioms Crossings.Geometry.Window.chart_all_dates
#check Crossings.Geometry.Window.e_gap_lim
#print axioms Crossings.Geometry.Window.e_gap_lim
#check Crossings.Geometry.Window.event_for_dates
#print axioms Crossings.Geometry.Window.event_for_dates

#print Crossings.Geometry.ht
#print Crossings.Geometry.last
#print Crossings.Geometry.even
#print Crossings.Geometry.Lim
#print Crossings.Geometry.Window
#print Crossings.Geometry.Window.Within
#print Crossings.Geometry.Window.scale
#print Crossings.Geometry.Window.N
#print Crossings.Geometry.Window.X
#print Crossings.Geometry.Window.S
#print Crossings.Geometry.Window.p
#print Crossings.Geometry.Window.h₀
#print Crossings.Geometry.Window.θ
#print Crossings.Geometry.Window.band
#print Crossings.Geometry.Window.I
#print Crossings.Geometry.Window.q
#print Crossings.Geometry.Window.e
#print Crossings.Geometry.Window.Shadow
#print Crossings.Geometry.Window.RationalHit
#print Crossings.Geometry.Window.removed
#print Crossings.Geometry.Window.G
#print Crossings.Geometry.Window.cap
#print Crossings.Geometry.familySup
#print Crossings.Geometry.Window.RobustDate
#print Crossings.Geometry.Window.Dates
#print Crossings.Geometry.Window.stateField
#print Crossings.Geometry.Window.StateAI
#print Crossings.Geometry.Window.PairAI
#print Crossings.Geometry.Window.Both
#print Crossings.Geometry.Window.EitherAtSome
#print Crossings.Geometry.AtomlessOn
#print Crossings.Geometry.LebesgueOn
#print Crossings.Geometry.IsCantor
#print Crossings.Geometry.AllDistinct
#print Crossings.Geometry.Window.Dependent
#print Crossings.Geometry.Window.LastCrossings
#print Crossings.Geometry.Window.RefinedCrossings
#print Crossings.Geometry.Window.smallField
#print Crossings.Geometry.Window.coeffField
#print Crossings.Geometry.Window.event
#print Crossings.Geometry.Window.Simultaneous
#print Crossings.Geometry.EventData
#print Crossings.Geometry.Window.Link

-- 4.2   Countably many classes of times
#check Crossings.Geometry.Window.time_class_lemma
#print axioms Crossings.Geometry.Window.time_class_lemma
#check Crossings.Geometry.Window.exceptional_slopes
#print axioms Crossings.Geometry.Window.exceptional_slopes
#check Crossings.Geometry.Window.exceptional_intercepts
#print axioms Crossings.Geometry.Window.exceptional_intercepts
#check Crossings.Parameters.choose_rows
#print axioms Crossings.Parameters.choose_rows
#check Crossings.Parameters.diag_li
#print axioms Crossings.Parameters.diag_li
#check Crossings.Parameters.diag_ai
#print axioms Crossings.Parameters.diag_ai
#check Crossings.Parameters.specialize
#print axioms Crossings.Parameters.specialize
#check Crossings.Parameters.Controlled.fsigma
#print axioms Crossings.Parameters.Controlled.fsigma
#check Crossings.Parameters.Tight.exceptional
#print axioms Crossings.Parameters.Tight.exceptional
#check Crossings.Geometry.Window.alg_meas
#print axioms Crossings.Geometry.Window.alg_meas
#check Crossings.Geometry.Window.algClass_origin
#print axioms Crossings.Geometry.Window.algClass_origin
#check Crossings.Geometry.Window.vertical_tight
#print axioms Crossings.Geometry.Window.vertical_tight
#check Crossings.Geometry.Window.horizontal_tight
#print axioms Crossings.Geometry.Window.horizontal_tight
#check Crossings.Gap.Data.local_inclusion
#print axioms Crossings.Gap.Data.local_inclusion
#check Crossings.Gap.Data.closed_fiber
#print axioms Crossings.Gap.Data.closed_fiber
#check Crossings.Gap.Data.countable_classes
#print axioms Crossings.Gap.Data.countable_classes
#check Crossings.Geometry.Window.split_classes
#print axioms Crossings.Geometry.Window.split_classes

#print Crossings.Parameters.A
#print Crossings.Parameters.tiny
#print Crossings.Parameters.wideC
#print Crossings.Parameters.enlarge
#print Crossings.Parameters.diag
#print Crossings.Parameters.LF
#print Crossings.Parameters.component
#print Crossings.Parameters.ground
#print Crossings.Parameters.extended
#print Crossings.Parameters.Formats.Fails
#print Crossings.Geometry.Window.horizontal
#print Crossings.Geometry.Window.vertical
#print Crossings.Geometry.Window.algClass
#print Crossings.Geometry.Window.BClass
#print Crossings.Geometry.Window.Fiber
#print Crossings.Geometry.timeClass

-- 4.3   Simultaneous length and prime discounts
#check Crossings.Geometry.Window.full_packing
#print axioms Crossings.Geometry.Window.full_packing
#check Crossings.Geometry.Window.packing
#print axioms Crossings.Geometry.Window.packing
#check Crossings.Geometry.Window.packing_finset
#print axioms Crossings.Geometry.Window.packing_finset
#check Crossings.Geometry.Window.prime_discount
#print axioms Crossings.Geometry.Window.prime_discount
#check Crossings.Gap.Data.shorterr
#print axioms Crossings.Gap.Data.shorterr
#check Crossings.Geometry.Window.exchange
#print axioms Crossings.Geometry.Window.exchange
#check Crossings.Geometry.Window.decompose
#print axioms Crossings.Geometry.Window.decompose
#check Crossings.Geometry.Window.pack_adjusted
#print axioms Crossings.Geometry.Window.pack_adjusted
#check Crossings.Geometry.Window.pack_bound
#print axioms Crossings.Geometry.Window.pack_bound
#check Crossings.Geometry.Window.budget
#print axioms Crossings.Geometry.Window.budget
#check Crossings.Geometry.Window.power_budget
#print axioms Crossings.Geometry.Window.power_budget

#print Crossings.Geometry.Segment
#print Crossings.Geometry.Family
#print Crossings.Geometry.Packed
#print Crossings.Geometry.len
#print Crossings.Geometry.gaps
#print Crossings.Geometry.low
#print Crossings.Geometry.DisjointInteriors
#print Crossings.Geometry.Budget
#print Crossings.Geometry.Window.Saving
#print Crossings.Geometry.Window.oddMass

-- 4.4   Independent times under an endpoint condition
#check Crossings.Geometry.Window.independent_times_endpoint
#print axioms Crossings.Geometry.Window.independent_times_endpoint
#check Crossings.Geometry.Window.independent_times
#print axioms Crossings.Geometry.Window.independent_times
#check Crossings.Geometry.Window.time_result
#print axioms Crossings.Geometry.Window.time_result
#check Crossings.Geometry.Boundary.zero_slack
#print axioms Crossings.Geometry.Boundary.zero_slack
#check Crossings.Geometry.Window.time_event
#print axioms Crossings.Geometry.Window.time_event
#check Crossings.Geometry.Window.time_crossings
#print axioms Crossings.Geometry.Window.time_crossings
#check Crossings.Geometry.Window.algClass_time_null
#print axioms Crossings.Geometry.Window.algClass_time_null
#check Crossings.Geometry.Window.exceptional_outside
#print axioms Crossings.Geometry.Window.exceptional_outside
#check Crossings.Geometry.cover_packed
#print axioms Crossings.Geometry.cover_packed
#check Crossings.Geometry.Boundary.no_cantor
#print axioms Crossings.Geometry.Boundary.no_cantor
#check Crossings.Geometry.Window.endpoint_mass
#print axioms Crossings.Geometry.Window.endpoint_mass

#print Crossings.Geometry.times
#print Crossings.Geometry.discarded
#print Crossings.Geometry.Window.TimeCrossings
#print Crossings.Finite.size
#print Crossings.Geometry.Boundary.OddWindow

-- 5.1   Separation at specified dates
#check Crossings.Specified.specified_dates
#print axioms Crossings.Specified.specified_dates
#check Crossings.Specified.separated_value
#print axioms Crossings.Specified.separated_value
#check Crossings.Specified.fixed_support
#print axioms Crossings.Specified.fixed_support
#check Crossings.Specified.specialize_poly
#print axioms Crossings.Specified.specialize_poly
#check Crossings.Specified.target_algebraic
#print axioms Crossings.Specified.target_algebraic
#check Crossings.Arithmetic.Scale.absorb
#print axioms Crossings.Arithmetic.Scale.absorb
#check Crossings.Specified.interior_window
#print axioms Crossings.Specified.interior_window
#check Crossings.Specified.distinct_weights
#print axioms Crossings.Specified.distinct_weights
#check Crossings.Specified.negative_mono
#print axioms Crossings.Specified.negative_mono
#check Crossings.Geometry.Window.power_comparison
#print axioms Crossings.Geometry.Window.power_comparison
#check Crossings.Gap.Data.strict_polynomial
#print axioms Crossings.Gap.Data.strict_polynomial
#check Crossings.Gap.Data.no_approximation
#print axioms Crossings.Gap.Data.no_approximation

#print Crossings.Specified.Poly
#print Crossings.Specified.Nonconstant
#print Crossings.Specified.Near
#print Crossings.Specified.Interior
#print Crossings.Specified.Separated
#print Crossings.Specified.Low
#print Crossings.Specified.Target
#print Crossings.Specified.atDates
#print Crossings.Specified.mono
#print Crossings.Specified.weight

-- 5.2   Sampling with individual height scales
#check Crossings.Finite.moving_scales
#print axioms Crossings.Finite.moving_scales
#check Crossings.Finite.sample_between
#print axioms Crossings.Finite.sample_between
#check Crossings.Finite.primitive_cycles
#print axioms Crossings.Finite.primitive_cycles
#check Crossings.Finite.few_described
#print axioms Crossings.Finite.few_described
#check Crossings.Finite.cycle_criterion
#print axioms Crossings.Finite.cycle_criterion
#check Crossings.Arithmetic.cycle_gap
#print axioms Crossings.Arithmetic.cycle_gap
#check Crossings.Geometry.Window.pointLaw
#print axioms Crossings.Geometry.Window.pointLaw
#check Crossings.Finite.marker_detect
#print axioms Crossings.Finite.marker_detect
#check Crossings.Finite.Test.grid_witness
#print axioms Crossings.Finite.Test.grid_witness
#check Crossings.Finite.Independent.not_mark
#print axioms Crossings.Finite.Independent.not_mark
#check Crossings.Finite.PointLaw.not_mark
#print axioms Crossings.Finite.PointLaw.not_mark
#check Crossings.Finite.Gradual.cut
#print axioms Crossings.Finite.Gradual.cut
#check Crossings.Finite.PointLaw.survivors
#print axioms Crossings.Finite.PointLaw.survivors
#check Crossings.Finite.PointLaw.select
#print axioms Crossings.Finite.PointLaw.select
#check Crossings.Finite.Projects.count
#print axioms Crossings.Finite.Projects.count
#check Crossings.Finite.DistinctWindows.odd_limit
#print axioms Crossings.Finite.DistinctWindows.odd_limit
#check Crossings.Finite.ProductGap.cycles
#print axioms Crossings.Finite.ProductGap.cycles
#check Crossings.Finite.finite_linear_cover
#print axioms Crossings.Finite.finite_linear_cover
#check Crossings.Finite.share_vector
#print axioms Crossings.Finite.share_vector

#print Crossings.Finite.DistinctWindows
#print Crossings.Finite.scaledCount
#print Crossings.Finite.share
#print Crossings.Finite.shortcutShare
#print Crossings.Finite.allShare
#print Crossings.Finite.oddShare
#print Crossings.Finite.odds
#print Crossings.Finite.runs
#print Crossings.Finite.Jump
#print Crossings.Finite.Fixed
#print Crossings.Finite.Probe
#print Crossings.Finite.Mark
#print Crossings.Finite.MinCycle
#print Crossings.Finite.Described
#print Crossings.Finite.descriptions
#print Crossings.Finite.PointLaw
#print Crossings.Finite.ProductGap

-- 5.3   All last crossings and their enlargements
#check Crossings.Finite.all_records
#print axioms Crossings.Finite.all_records
#check Crossings.Finite.enlarged_records
#print axioms Crossings.Finite.enlarged_records
#check Crossings.Finite.open_criterion
#print axioms Crossings.Finite.open_criterion
#check Crossings.Finite.record_iff
#print axioms Crossings.Finite.record_iff
#check Crossings.Finite.records_enlarged
#print axioms Crossings.Finite.records_enlarged
#check Crossings.Finite.Enlarged.start
#print axioms Crossings.Finite.Enlarged.start
#check Crossings.Finite.suffix_mass
#print axioms Crossings.Finite.suffix_mass
#check Crossings.Finite.PointLaw.records_bound
#print axioms Crossings.Finite.PointLaw.records_bound
#check Crossings.Finite.frequency_open
#print axioms Crossings.Finite.frequency_open
#check Crossings.Frequency.criterion
#print axioms Crossings.Frequency.criterion

#print Crossings.Finite.trough
#print Crossings.Finite.Record
#print Crossings.Finite.records
#print Crossings.Finite.Near
#print Crossings.Finite.Enlarged
#print Crossings.Finite.RecordsBound
#print Crossings.Finite.openAverage

-- 5.4   Three clocks on the same trajectory
#check Crossings.Finite.three_clocks
#print axioms Crossings.Finite.three_clocks
#check Crossings.Finite.terminal_clocks
#print axioms Crossings.Finite.terminal_clocks
#check Crossings.Finite.ordinary_n
#print axioms Crossings.Finite.ordinary_n
#check Crossings.Finite.ordinary_at
#print axioms Crossings.Finite.ordinary_at
#check Crossings.Finite.ordinary_after
#print axioms Crossings.Finite.ordinary_after
#check Crossings.Finite.Selection.clocks
#print axioms Crossings.Finite.Selection.clocks
#check Crossings.Finite.DistinctWindows.limit_max
#print axioms Crossings.Finite.DistinctWindows.limit_max
#check Crossings.Finite.DistinctWindows.limit_ordinary
#print axioms Crossings.Finite.DistinctWindows.limit_ordinary

#print Crossings.Finite.ordinaryStep
#print Crossings.Finite.offset
#print Crossings.Finite.project
#print Crossings.Finite.attached
#print Crossings.Finite.ordinary
#print Crossings.Finite.ordinaryShare
#print Crossings.Finite.root
#print Crossings.Finite.maximumShare
#print Crossings.Finite.maxBound
#print Crossings.Finite.ordinaryBound
#print Crossings.Finite.ThreeClocks

-- 6.1   Recovering the surviving measure from finite counts
#check Crossings.Finite.optimal_windows
#print axioms Crossings.Finite.optimal_windows
#check Crossings.Finite.optimal_count
#print axioms Crossings.Finite.optimal_count
#check Crossings.Finite.component_bounds
#print axioms Crossings.Finite.component_bounds
#check Crossings.Finite.component_exact
#print axioms Crossings.Finite.component_exact
#check Crossings.Finite.arity_limit
#print axioms Crossings.Finite.arity_limit
#check Crossings.Finite.Mode.component_upper
#print axioms Crossings.Finite.Mode.component_upper
#check Crossings.Finite.Mode.centre_min
#print axioms Crossings.Finite.Mode.centre_min
#check Crossings.Finite.Mode.budget_zero
#print axioms Crossings.Finite.Mode.budget_zero
#check Crossings.Finite.Mode.reverse_limits
#print axioms Crossings.Finite.Mode.reverse_limits
#check Crossings.Finite.Mode.arity_zero
#print axioms Crossings.Finite.Mode.arity_zero
#check Crossings.Finite.Mode.reverse_arity
#print axioms Crossings.Finite.Mode.reverse_arity
#check Crossings.Finite.Mode.arity_zero_three
#print axioms Crossings.Finite.Mode.arity_zero_three
#check Crossings.Finite.Mode.arity_F_zero_three
#print axioms Crossings.Finite.Mode.arity_F_zero_three
#check Crossings.Finite.Mode.reverse_arity_three
#print axioms Crossings.Finite.Mode.reverse_arity_three
#check Crossings.Finite.Mode.reverse_arity_limits_three
#print axioms Crossings.Finite.Mode.reverse_arity_limits_three
#check Crossings.Finite.intercept_add_two_pow_le
#print axioms Crossings.Finite.intercept_add_two_pow_le
#check Crossings.Finite.three_term_test
#print axioms Crossings.Finite.three_term_test
#check Crossings.Finite.bad_of_short_gap
#print axioms Crossings.Finite.bad_of_short_gap
#check Crossings.Finite.short_date_gap
#print axioms Crossings.Finite.short_date_gap
#check Crossings.Finite.Mode.arity_best_zero_three
#print axioms Crossings.Finite.Mode.arity_best_zero_three
#check Crossings.Finite.Mode.vector_min
#print axioms Crossings.Finite.Mode.vector_min
#check Crossings.Finite.Mode.F_lim
#print axioms Crossings.Finite.Mode.F_lim
#check Crossings.Finite.Mode.sandwich
#print axioms Crossings.Finite.Mode.sandwich
#check Crossings.Finite.Mode.inner_lim
#print axioms Crossings.Finite.Mode.inner_lim
#check Crossings.Finite.Mode.outer_lim
#print axioms Crossings.Finite.Mode.outer_lim
#check Crossings.Finite.Mode.inner_lower
#print axioms Crossings.Finite.Mode.inner_lower
#check Crossings.Finite.Mode.outer_upper
#print axioms Crossings.Finite.Mode.outer_upper
#check Crossings.Finite.Common.finite_list
#print axioms Crossings.Finite.Common.finite_list
#check Crossings.Finite.Mode.minimax
#print axioms Crossings.Finite.Mode.minimax
#check Crossings.Finite.component_list
#print axioms Crossings.Finite.component_list
#check Crossings.Finite.FullFormat.four_terms
#print axioms Crossings.Finite.FullFormat.four_terms
#check Crossings.Finite.FullFormat.bad_collision
#print axioms Crossings.Finite.FullFormat.bad_collision
#check Crossings.Finite.exactCount_few
#print axioms Crossings.Finite.exactCount_few
#check Crossings.Finite.weighted_tuples
#print axioms Crossings.Finite.weighted_tuples
#check Crossings.Finite.Mode.weighted_bound
#print axioms Crossings.Finite.Mode.weighted_bound
#check Crossings.Finite.Mode.weighted_inner
#print axioms Crossings.Finite.Mode.weighted_inner
#check Crossings.Finite.Mode.arity_bound
#print axioms Crossings.Finite.Mode.arity_bound
#check Crossings.Finite.cover_by_centres
#print axioms Crossings.Finite.cover_by_centres
#check Crossings.Finite.radius_exists
#print axioms Crossings.Finite.radius_exists

#print Crossings.Finite.FullFormat
#print Crossings.Finite.best
#print Crossings.Finite.Mode
#print Crossings.Finite.StateLevels
#print Crossings.Finite.Exact
#print Crossings.Finite.Mode.count
#print Crossings.Finite.Mode.rate
#print Crossings.Finite.Mode.F
#print Crossings.Finite.Mode.inner
#print Crossings.Finite.Ends

-- 6.2   Testing a parity word and the endpoint
#check Crossings.Finite.parity_bound
#print axioms Crossings.Finite.parity_bound
#check Crossings.Finite.parity_bounded
#print axioms Crossings.Finite.parity_bounded
#check Crossings.Finite.parity_shifted
#print axioms Crossings.Finite.parity_shifted
#check Crossings.Finite.parity_endpoint
#print axioms Crossings.Finite.parity_endpoint
#check Crossings.Finite.checkWord_iff
#print axioms Crossings.Finite.checkWord_iff
#check Crossings.Finite.word_examples
#print axioms Crossings.Finite.word_examples
#check Crossings.Finite.Lawful.speed
#print axioms Crossings.Finite.Lawful.speed
#check Crossings.Finite.DiscountLaw.speed
#print axioms Crossings.Finite.DiscountLaw.speed
#check Crossings.Finite.run_speed
#print axioms Crossings.Finite.run_speed
#check Crossings.Finite.run_two
#print axioms Crossings.Finite.run_two
#check Crossings.Finite.Lawful.short_runs
#print axioms Crossings.Finite.Lawful.short_runs
#check Crossings.Finite.DiscountLaw.short_runs
#print axioms Crossings.Finite.DiscountLaw.short_runs
#check Crossings.Finite.DiscountLaw.full
#print axioms Crossings.Finite.DiscountLaw.full

#print Crossings.Finite.SmallWord
#print Crossings.Finite.WordBound
#print Crossings.Finite.NoLong
#print Crossings.Finite.speedHyp
#print Crossings.Finite.startWords
#print Crossings.Finite.RunBound
#print Crossings.Finite.ShortRuns
#print Crossings.Finite.inputs
#print Crossings.Finite.output
#print Crossings.Finite.checkWord

-- 6.3   Random prefixes with positive drift
#check Crossings.Finite.random_prefixes
#print axioms Crossings.Finite.random_prefixes
#check Crossings.Finite.representative_unique
#print axioms Crossings.Finite.representative_unique
#check Crossings.Finite.common_prefix
#print axioms Crossings.Finite.common_prefix
#check Crossings.Finite.small_prefix
#print axioms Crossings.Finite.small_prefix
#check Crossings.Finite.Bernoulli.avoid
#print axioms Crossings.Finite.Bernoulli.avoid
#check Crossings.Finite.Bernoulli.typical
#print axioms Crossings.Finite.Bernoulli.typical
#check Crossings.Finite.Representative.error
#print axioms Crossings.Finite.Representative.error
#check Crossings.Finite.random_rise
#print axioms Crossings.Finite.random_rise
#check Crossings.Finite.typical_fraction
#print axioms Crossings.Finite.typical_fraction

#print Crossings.Finite.Bernoulli
#print Crossings.Finite.Representative
#print Crossings.Finite.AvoidsLong
#print Crossings.Finite.bandLevels
#print Crossings.Finite.worstLevels
#print Crossings.Finite.rise

-- 6.4   Prescription by aligned parity blocks
#check Crossings.PrescriptionBridge.theorem_6_4
#print axioms Crossings.PrescriptionBridge.theorem_6_4
#check Crossings.PrescriptionBridge.construction
#print axioms Crossings.PrescriptionBridge.construction
#check Crossings.PrescriptionBridge.initial_segment
#print axioms Crossings.PrescriptionBridge.initial_segment
#check Crossings.Tail.initial_segment_limit
#print axioms Crossings.Tail.initial_segment_limit
#check Crossings.Tail.fraction_limit
#print axioms Crossings.Tail.fraction_limit
#check Crossings.Tail.all_odd_sharpness
#print axioms Crossings.Tail.all_odd_sharpness
#check Crossings.Tail.three_phases
#print axioms Crossings.Tail.three_phases
#check Crossings.Tail.three_primes_minimal
#print axioms Crossings.Tail.three_primes_minimal
#check Crossings.Tail.three_limit
#print axioms Crossings.Tail.three_limit
#check Crossings.PrescriptionBridge.date_eq
#print axioms Crossings.PrescriptionBridge.date_eq
#check Crossings.PrescriptionBridge.shadow_iff
#print axioms Crossings.PrescriptionBridge.shadow_iff
#check Crossings.PrescriptionBridge.Realized.exact
#print axioms Crossings.PrescriptionBridge.Realized.exact
#check Crossings.PrescriptionBridge.affine
#print axioms Crossings.PrescriptionBridge.affine
#check Crossings.PrescriptionBridge.inverse
#print axioms Crossings.PrescriptionBridge.inverse
#check Crossings.PrescriptionBridge.no_jumps
#print axioms Crossings.PrescriptionBridge.no_jumps
#check Crossings.PrescriptionBridge.Exact.removed
#print axioms Crossings.PrescriptionBridge.Exact.removed
#check Crossings.PrescriptionBridge.Initial.fraction
#print axioms Crossings.PrescriptionBridge.Initial.fraction
#check Crossings.PrescriptionBridge.tail_blocks
#print axioms Crossings.PrescriptionBridge.tail_blocks
#check Crossings.Tail.one_shared
#print axioms Crossings.Tail.one_shared
#check Crossings.Tail.full_at_one
#print axioms Crossings.Tail.full_at_one
#check Crossings.Tail.empty_at_zero
#print axioms Crossings.Tail.empty_at_zero
#check Crossings.Tail.all_odd_count
#print axioms Crossings.Tail.all_odd_count
#check Crossings.Tail.three_full
#print axioms Crossings.Tail.three_full
#check Crossings.Tail.three_support
#print axioms Crossings.Tail.three_support

#print Crossings.PrescriptionBridge.Orbit
#print Crossings.PrescriptionBridge.Realized
#print Crossings.PrescriptionBridge.Exact
#print Crossings.PrescriptionBridge.Initial
#print Crossings.Tail.Periodic
#print Crossings.Tail.PhaseSupport
#print Crossings.Tail.fraction
#print Crossings.Tail.threeFormat

-- 6.5   The finite block test
#check Crossings.PrescriptionBridge.Realized.block_test
#print axioms Crossings.PrescriptionBridge.Realized.block_test
#check Crossings.PrescriptionBridge.Realized.block_test_iff
#print axioms Crossings.PrescriptionBridge.Realized.block_test_iff
#check Crossings.PrescriptionBridge.three_blocks
#print axioms Crossings.PrescriptionBridge.three_blocks
#check Crossings.PrescriptionBridge.Realized.unique
#print axioms Crossings.PrescriptionBridge.Realized.unique
#check Crossings.PrescriptionBridge.Realized.test_eq
#print axioms Crossings.PrescriptionBridge.Realized.test_eq
#check Crossings.last_crossings_prescribed
#print axioms Crossings.last_crossings_prescribed
#check Crossings.prescription_relative
#print axioms Crossings.prescription_relative
#check Crossings.shadow_iff_height
#print axioms Crossings.shadow_iff_height
#check Crossings.integer_prescription
#print axioms Crossings.integer_prescription

#print Crossings.PrescriptionBridge.Test
#print Crossings.block
#print Crossings.schedule
#print Crossings.duration
#print Crossings.level

-- 6.6   Why four terms are necessary without parameters
#check Crossings.Sharp.three_term_counterexample
#print axioms Crossings.Sharp.three_term_counterexample
#check Crossings.Sharp.three_term_count
#print axioms Crossings.Sharp.three_term_count
#check Crossings.Sharp.state_pass
#print axioms Crossings.Sharp.state_pass
#check Crossings.Sharp.necessary
#print axioms Crossings.Sharp.necessary
#check Crossings.Sharp.recovery_iff
#print axioms Crossings.Sharp.recovery_iff
#check Crossings.Sharp.one_parameter_finite
#print axioms Crossings.Sharp.one_parameter_finite
#check Crossings.Sharp.one_parameter_zero
#print axioms Crossings.Sharp.one_parameter_zero
#check Crossings.Sharp.pair_pass
#print axioms Crossings.Sharp.pair_pass
#check Crossings.Sharp.no_survivors
#print axioms Crossings.Sharp.no_survivors
#check Crossings.Sharp.generic_weights
#print axioms Crossings.Sharp.generic_weights
#check Crossings.Sharp.suffix_formula
#print axioms Crossings.Sharp.suffix_formula
#check Crossings.Sharp.inner_eq_width
#print axioms Crossings.Sharp.inner_eq_width
#check Crossings.Sharp.outside_prime
#print axioms Crossings.Sharp.outside_prime
#check Crossings.Sharp.width_pos
#print axioms Crossings.Sharp.width_pos
#check Crossings.Sharp.width_eq
#print axioms Crossings.Sharp.width_eq
#check Crossings.Sharp.start_bound
#print axioms Crossings.Sharp.start_bound
#check Crossings.Sharp.valid_band
#print axioms Crossings.Sharp.valid_band
#check Crossings.Sharp.spanN_tendsto
#print axioms Crossings.Sharp.spanN_tendsto
#check Crossings.Sharp.lo_tendsto
#print axioms Crossings.Sharp.lo_tendsto
#check Crossings.Sharp.hi_tendsto
#print axioms Crossings.Sharp.hi_tendsto
#check Crossings.Sharp.suffix
#print axioms Crossings.Sharp.suffix
#check Crossings.Sharp.phase
#print axioms Crossings.Sharp.phase
#check Crossings.Sharp.crossing_late
#print axioms Crossings.Sharp.crossing_late
#check Crossings.Sharp.intercept_two
#print axioms Crossings.Sharp.intercept_two
#check Crossings.Sharp.moving_two
#print axioms Crossings.Sharp.moving_two
#check Crossings.Sharp.moving_prime
#print axioms Crossings.Sharp.moving_prime
#check Crossings.Sharp.ai_of_weight
#print axioms Crossings.Sharp.ai_of_weight
#check Crossings.Sharp.bad_lift
#print axioms Crossings.Sharp.bad_lift
#check Crossings.Sharp.one_not_offClass
#print axioms Crossings.Sharp.one_not_offClass
#check Crossings.Sharp.positive_offClass
#print axioms Crossings.Sharp.positive_offClass
#check Crossings.Sharp.translated_remainder
#print axioms Crossings.Sharp.translated_remainder
#check Crossings.Sharp.three_ratios
#print axioms Crossings.Sharp.three_ratios
#check Crossings.Sharp.Pair.isolate
#print axioms Crossings.Sharp.Pair.isolate
#check Crossings.Sharp.Pair.zeros
#print axioms Crossings.Sharp.Pair.zeros
#check Crossings.Sharp.Pair.three_terms
#print axioms Crossings.Sharp.Pair.three_terms
#check Crossings.Sharp.typical_ae
#print axioms Crossings.Sharp.typical_ae
#check Crossings.Sharp.typical_pass
#print axioms Crossings.Sharp.typical_pass
#check Crossings.Sharp.level_lower_of_passes
#print axioms Crossings.Sharp.level_lower_of_passes
#check Crossings.Sharp.arity_of_inner_eq
#print axioms Crossings.Sharp.arity_of_inner_eq
#print Crossings.Sharp.half
#print Crossings.Sharp.spanN
#print Crossings.Sharp.start
#print Crossings.Sharp.lo
#print Crossings.Sharp.hi
#print Crossings.Sharp.left
#print Crossings.Sharp.width
#print Crossings.Sharp.right
#print Crossings.Sharp.periodicWindow
#print Crossings.Sharp.phaseAbs
#print Crossings.Sharp.halfPower
#print Crossings.Sharp.mainFactor
#print Crossings.Sharp.moving
#print Crossings.Sharp.intercept
#print Crossings.Sharp.offClass
#print Crossings.Sharp.Pair.forms
#print Crossings.Sharp.Typical
#print Crossings.Sharp.Passes
#print Crossings.Sharp.Recovers
