import Crossings

/-! Axiom dependencies of the public declarations named in the sources.
Review the mathematical hypotheses separately in Statements.lean. -/


-- Crossings.Algebra
#print axioms Crossings.pivot_independence
#print axioms Crossings.finite_span_of_coordinates
#print axioms Crossings.vanishing_cost
#print axioms Crossings.error_exchange
#print axioms Crossings.discriminant_clear
#print axioms Crossings.intermediate_cut

-- Crossings.Applications.Arity
#print axioms Crossings.Finite.Mode.weighted_bound
#print axioms Crossings.Finite.Mode.weighted_inner
#print axioms Crossings.Finite.Mode.arity_bound
#print axioms Crossings.Finite.arity_limit
#print axioms Crossings.Finite.Mode.arity_zero
#print axioms Crossings.Finite.Mode.reverse_arity

-- Crossings.Applications.Clocks
#print axioms Crossings.Finite.sample_between
#print axioms Crossings.Finite.moving_scales
#print axioms Crossings.Finite.enlarged_records
#print axioms Crossings.Finite.three_clocks
#print axioms Crossings.Finite.terminal_clocks
#print axioms Crossings.Finite.primitive_cycles
#print axioms Crossings.Finite.few_described
#print axioms Crossings.Finite.cycle_criterion
#print axioms Crossings.Finite.all_records

-- Crossings.Applications.Components
#print axioms Crossings.Finite.component_list
#print axioms Crossings.Finite.Mode.component_upper
#print axioms Crossings.Finite.component_bounds
#print axioms Crossings.Finite.component_exact

-- Crossings.Applications.Dependence
#print axioms Crossings.Geometry.Window.pair_obstructed
#print axioms Crossings.Geometry.Window.states_obstructed
#print axioms Crossings.Geometry.Window.stateField
#print axioms Crossings.Geometry.Window.StateAI
#print axioms Crossings.Geometry.Window.PairAI
#print axioms Crossings.Geometry.Window.Both
#print axioms Crossings.Geometry.Window.both
#print axioms Crossings.Geometry.Window.dates_dependent
#print axioms Crossings.Geometry.Window.crossing_dates
#print axioms Crossings.Geometry.Window.removed_dependent
#print axioms Crossings.Geometry.Window.EitherAtSome
#print axioms Crossings.Geometry.Window.either_dependent
#print axioms Crossings.Geometry.Window.either_of_both
#print axioms Crossings.Geometry.Window.both_dependent
#print axioms Crossings.Geometry.Window.event_dependent
#print axioms Crossings.Geometry.Window.robust_observe

-- Crossings.Applications.Endpoint
#print axioms Crossings.Geometry.Window.endpoint_mass
#print axioms Crossings.Geometry.Window.independent_times_endpoint
#print axioms Crossings.Finite.finite_trajectories_endpoint

-- Crossings.Applications.FiniteResults
#print axioms Crossings.Finite.shortfinite
#print axioms Crossings.Finite.bounded_power
#print axioms Crossings.Finite.shifted_power
#print axioms Crossings.Finite.optimal_count
#print axioms Crossings.Finite.parity_bound
#print axioms Crossings.Finite.parity_bounded
#print axioms Crossings.Finite.parity_shifted
#print axioms Crossings.Finite.parity_endpoint
#print axioms Crossings.Finite.random_prefixes
#print axioms Crossings.Finite.finite_trajectories
#print axioms Crossings.Finite.power_examples

-- Crossings.Applications.Last
#print axioms Crossings.Geometry.Window.time_class_lemma
#print axioms Crossings.Geometry.Window.last_crossings_result
#print axioms Crossings.Geometry.Window.last_either
#print axioms Crossings.Geometry.Window.time_result
#print axioms Crossings.Geometry.Window.limitLaw
#print axioms Crossings.Geometry.Window.lawful
#print axioms Crossings.Geometry.Window.pointLaw
#print axioms Crossings.Geometry.Window.boundedLaw
#print axioms Crossings.Geometry.Window.shiftedLaw

-- Crossings.Applications.MaximalPairs
#print axioms Crossings.Geometry.Window.pair_maximal

-- Crossings.Applications.ParameterBudget
#print axioms Crossings.Finite.cover_by_centres
#print axioms Crossings.Finite.Mode.centre_min
#print axioms Crossings.Finite.radius_exists
#print axioms Crossings.Finite.Mode.budget_zero
#print axioms Crossings.Finite.Mode.reverse_limits

-- Crossings.Applications.Polynomials
#print axioms Crossings.Specified.Exp
#print axioms Crossings.Specified.Poly
#print axioms Crossings.Specified.mono
#print axioms Crossings.Specified.weight
#print axioms Crossings.Specified.atDates
#print axioms Crossings.Specified.Separated
#print axioms Crossings.Specified.Nonconstant
#print axioms Crossings.Specified.Low
#print axioms Crossings.Specified.Near
#print axioms Crossings.Specified.Interior
#print axioms Crossings.Specified.Target
#print axioms Crossings.Specified.fixed_support
#print axioms Crossings.Specified.fixed_term
#print axioms Crossings.Specified.specialize_mono
#print axioms Crossings.Specified.specialize_poly
#print axioms Crossings.Specified.target_algebraic

-- Crossings.Applications.ProductGap
#print axioms Crossings.Arithmetic.Scale.binomial
#print axioms Crossings.Arithmetic.cycle_gap

-- Crossings.Applications.Separation
#print axioms Crossings.Specified.mono_unit
#print axioms Crossings.Specified.polynomial_bound
#print axioms Crossings.Specified.impossible
#print axioms Crossings.Specified.negative_weight
#print axioms Crossings.Specified.interior_window
#print axioms Crossings.Specified.weight_rate
#print axioms Crossings.Specified.date_weight
#print axioms Crossings.Specified.distinct_weights
#print axioms Crossings.Specified.interior_time
#print axioms Crossings.Specified.negative_mono
#print axioms Crossings.Specified.minimum_term

-- Crossings.Applications.Specified
#print axioms Crossings.Specified.Lower
#print axioms Crossings.Specified.no_fixed_failure
#print axioms Crossings.Specified.separated_value
#print axioms Crossings.Specified.Nonconstant.support
#print axioms Crossings.Specified.specified_dates

-- Crossings.Applications.Units
#print axioms Crossings.Arithmetic.log_split
#print axioms Crossings.Arithmetic.absoluteOutside
#print axioms Crossings.Arithmetic.absoluteOutside_eq
#print axioms Crossings.Arithmetic.Scale.SU_iff
#print axioms Crossings.Arithmetic.Scale.sum_weights
#print axioms Crossings.Arithmetic.Scale.unit_inj
#print axioms Crossings.Arithmetic.Scale.monomials
#print axioms Crossings.Arithmetic.Scale.monomial_value
#print axioms Crossings.Arithmetic.Scale.arbitrary_products

-- Crossings.Applications.Windows
#print axioms Crossings.Geometry.Window.removed_rational
#print axioms Crossings.Geometry.Window.survivors_rational
#print axioms Crossings.Geometry.Window.rational_link
#print axioms Crossings.Geometry.Window.measured_levels
#print axioms Crossings.Geometry.Window.rational_crossings
#print axioms Crossings.Geometry.Window.last_crossing_sequences
#print axioms Crossings.Geometry.Window.independent_times
#print axioms Crossings.Finite.optimal_windows

-- Crossings.Applications.WordTest
#print axioms Crossings.Finite.word_examples

-- Crossings.Arithmetic.ArithmeticData
#print axioms Crossings.Arithmetic.Scale.G
#print axioms Crossings.Arithmetic.Scale.BP
#print axioms Crossings.Arithmetic.Scale.B
#print axioms Crossings.Arithmetic.Scale.B_gen
#print axioms Crossings.Arithmetic.Scale.pure_mem
#print axioms Crossings.Arithmetic.Scale.BP_mono
#print axioms Crossings.Arithmetic.Scale.BP_le
#print axioms Crossings.Arithmetic.Scale.B_pure
#print axioms Crossings.Arithmetic.Scale.powers
#print axioms Crossings.Arithmetic.Scale.BP_eq
#print axioms Crossings.Arithmetic.Scale.common_primes
#print axioms Crossings.Arithmetic.Scale.data
#print axioms Crossings.Arithmetic.Scale.B_iff

-- Crossings.Arithmetic.Budget
#print axioms Crossings.Arithmetic.Scale.basis_cost
#print axioms Crossings.Arithmetic.Scale.many_summable
#print axioms Crossings.Arithmetic.Scale.basis_bound
#print axioms Crossings.Arithmetic.Scale.finite_budget

-- Crossings.Arithmetic.Completion
#print axioms Crossings.Arithmetic.complete_family
#print axioms Crossings.Arithmetic.Scale.get_forms
#print axioms Crossings.Arithmetic.Scale.fixed_incomplete_fin
#print axioms Crossings.Arithmetic.Scale.fixed_incomplete

-- Crossings.Arithmetic.Cost
#print axioms Crossings.Arithmetic.topLog
#print axioms Crossings.Arithmetic.lv_top
#print axioms Crossings.Arithmetic.top_le
#print axioms Crossings.Arithmetic.top_eq
#print axioms Crossings.Arithmetic.cost_exists
#print axioms Crossings.Arithmetic.cost
#print axioms Crossings.Arithmetic.cost_eq
#print axioms Crossings.Arithmetic.cost_mono
#print axioms Crossings.Arithmetic.cost_upper
#print axioms Crossings.Arithmetic.cost_lower
#print axioms Crossings.Arithmetic.cost_tensor
#print axioms Crossings.Arithmetic.Scale.A
#print axioms Crossings.Arithmetic.Scale.A_spec
#print axioms Crossings.Arithmetic.Scale.A_spec'
#print axioms Crossings.Arithmetic.Scale.A_upper
#print axioms Crossings.Arithmetic.Scale.A_comp
#print axioms Crossings.Arithmetic.Scale.A_tensor

-- Crossings.Arithmetic.Fields
#print axioms Crossings.Arithmetic.heightSeq
#print axioms Crossings.Arithmetic.Growth
#print axioms Crossings.Arithmetic.Growth.accepts
#print axioms Crossings.Arithmetic.Growth.accepts_seq
#print axioms Crossings.Arithmetic.Growth.field
#print axioms Crossings.Arithmetic.Growth.mem
#print axioms Crossings.Arithmetic.Scale.big
#print axioms Crossings.Arithmetic.Scale.little
#print axioms Crossings.Arithmetic.Scale.L
#print axioms Crossings.Arithmetic.Scale.small
#print axioms Crossings.Arithmetic.Scale.mem_L
#print axioms Crossings.Arithmetic.Scale.mem_small
#print axioms Crossings.Arithmetic.Scale.small_le
#print axioms Crossings.Arithmetic.Scale.K
#print axioms Crossings.Arithmetic.Scale.realiz
#print axioms Crossings.Arithmetic.Scale.seq_realiz
#print axioms Crossings.Arithmetic.Scale.realiz_eq
#print axioms Crossings.Arithmetic.Scale.realiz_nz
#print axioms Crossings.Arithmetic.Scale.bdd
#print axioms Crossings.Arithmetic.Scale.h
#print axioms Crossings.Arithmetic.Scale.h_spec
#print axioms Crossings.Arithmetic.Scale.h_spec'
#print axioms Crossings.Arithmetic.Scale.h_nonneg
#print axioms Crossings.Arithmetic.Scale.mem_K
#print axioms Crossings.Arithmetic.Scale.h_add
#print axioms Crossings.Arithmetic.Scale.h_mul
#print axioms Crossings.Arithmetic.Scale.h_inv

-- Crossings.Arithmetic.FixedForms
#print axioms Crossings.Arithmetic.ev_choose
#print axioms Crossings.Arithmetic.seq_rat
#print axioms Crossings.Arithmetic.rat_mem
#print axioms Crossings.Arithmetic.cost_lower_sum
#print axioms Crossings.Arithmetic.Scale.Z
#print axioms Crossings.Arithmetic.Scale.form
#print axioms Crossings.Arithmetic.Scale.form_ne
#print axioms Crossings.Arithmetic.Scale.seq_form
#print axioms Crossings.Arithmetic.Scale.A_coord
#print axioms Crossings.Arithmetic.Scale.fixed_one
#print axioms Crossings.Arithmetic.Scale.exists_scaled
#print axioms Crossings.Arithmetic.Scale.fixed_many
#print axioms Crossings.Arithmetic.Scale.fixed

-- Crossings.Arithmetic.Fractions
#print axioms Crossings.Arithmetic.ClosedOps
#print axioms Crossings.Arithmetic.ClosedOps.denominator
#print axioms Crossings.Arithmetic.ClosedOps.common
#print axioms Crossings.Arithmetic.span_ops
#print axioms Crossings.Arithmetic.Scale.BPQ
#print axioms Crossings.Arithmetic.Scale.BQ
#print axioms Crossings.Arithmetic.Scale.wide
#print axioms Crossings.Arithmetic.Scale.wideAll
#print axioms Crossings.Arithmetic.Scale.small_le_BPQ
#print axioms Crossings.Arithmetic.Scale.BPQ_le
#print axioms Crossings.Arithmetic.Scale.BPQ_mem
#print axioms Crossings.Arithmetic.Scale.BQ_mem
#print axioms Crossings.Arithmetic.Scale.BPQ_pure
#print axioms Crossings.Arithmetic.Scale.wide_mono
#print axioms Crossings.Arithmetic.Scale.BPQ_wide
#print axioms Crossings.Arithmetic.Scale.BQ_le
#print axioms Crossings.Arithmetic.Scale.wide_le
#print axioms Crossings.Arithmetic.Scale.BQ_wideAll
#print axioms Crossings.Arithmetic.Scale.wideAll_iff
#print axioms Crossings.Arithmetic.Scale.coefficient_span
#print axioms Crossings.Arithmetic.Scale.li_wide
#print axioms Crossings.Arithmetic.Scale.li_wideAll

-- Crossings.Arithmetic.Growth
#print axioms Crossings.Arithmetic.growth_barrier
#print axioms Crossings.Arithmetic.Box.mon
#print axioms Crossings.Arithmetic.Box.M
#print axioms Crossings.Arithmetic.Box.size
#print axioms Crossings.Arithmetic.Box.one
#print axioms Crossings.Arithmetic.Box.pos
#print axioms Crossings.Arithmetic.Box.bound
#print axioms Crossings.Arithmetic.Box.multiply
#print axioms Crossings.Arithmetic.Box.g
#print axioms Crossings.Arithmetic.Box.free
#print axioms Crossings.Arithmetic.Box.mem
#print axioms Crossings.Arithmetic.Box.gen

-- Crossings.Arithmetic.Height
#print axioms Crossings.Arithmetic.ht_nonneg
#print axioms Crossings.Arithmetic.ht_zero
#print axioms Crossings.Arithmetic.ht_one
#print axioms Crossings.Arithmetic.ht_neg
#print axioms Crossings.Arithmetic.ht_inv
#print axioms Crossings.Arithmetic.ht_pow
#print axioms Crossings.Arithmetic.ht_zpow
#print axioms Crossings.Arithmetic.ht_mul
#print axioms Crossings.Arithmetic.ht_div
#print axioms Crossings.Arithmetic.ht_add
#print axioms Crossings.Arithmetic.ht_sub
#print axioms Crossings.Arithmetic.ht_sum
#print axioms Crossings.Arithmetic.ht_prod
#print axioms Crossings.Arithmetic.ht_nat
#print axioms Crossings.Arithmetic.ht_int

-- Crossings.Arithmetic.Larger
#print axioms Crossings.Arithmetic.Scale.scale_le
#print axioms Crossings.Arithmetic.Scale.scale_strict
#print axioms Crossings.Arithmetic.Scale.scale_small
#print axioms Crossings.Arithmetic.Scale.augment
#print axioms Crossings.Arithmetic.Scale.augment_ge
#print axioms Crossings.Arithmetic.Scale.augment_mem
#print axioms Crossings.Arithmetic.Scale.exists_larger
#print axioms Crossings.Arithmetic.li_subfield
#print axioms Crossings.Arithmetic.li_map
#print axioms Crossings.Arithmetic.li_mono
#print axioms Crossings.Arithmetic.span_scalar_mono
#print axioms Crossings.Arithmetic.span_scalar_closed
#print axioms Crossings.Arithmetic.li_ratio
#print axioms Crossings.Arithmetic.Scale.K_map
#print axioms Crossings.Arithmetic.Scale.small_units
#print axioms Crossings.Arithmetic.Scale.small_no_one
#print axioms Crossings.Arithmetic.Scale.no_one
#print axioms Crossings.Arithmetic.Scale.ratio_of_mem
#print axioms Crossings.Arithmetic.Scale.unrestricted_li

-- Crossings.Arithmetic.Limits
#print axioms Crossings.Arithmetic.Ultra
#print axioms Crossings.Arithmetic.Q
#print axioms Crossings.Arithmetic.seq
#print axioms Crossings.Arithmetic.seq_eq
#print axioms Crossings.Arithmetic.seq_ne
#print axioms Crossings.Arithmetic.seq_zero
#print axioms Crossings.Arithmetic.seq_nz
#print axioms Crossings.Arithmetic.rep
#print axioms Crossings.Arithmetic.seq_rep
#print axioms Crossings.Arithmetic.rep_seq
#print axioms Crossings.Arithmetic.rep_eq
#print axioms Crossings.Arithmetic.bounded_limit
#print axioms Crossings.Arithmetic.has_limit
#print axioms Crossings.Arithmetic.Scale
#print axioms Crossings.Arithmetic.Scale.pos
#print axioms Crossings.Arithmetic.Scale.one
#print axioms Crossings.Arithmetic.Scale.cofinal
#print axioms Crossings.Arithmetic.Scale.Bdd
#print axioms Crossings.Arithmetic.Scale.Rate
#print axioms Crossings.Arithmetic.Scale.rate
#print axioms Crossings.Arithmetic.Scale.Rate.eq
#print axioms Crossings.Arithmetic.Scale.Rate.congr
#print axioms Crossings.Arithmetic.Scale.Rate.add
#print axioms Crossings.Arithmetic.Scale.Rate.sub
#print axioms Crossings.Arithmetic.Scale.Rate.neg
#print axioms Crossings.Arithmetic.Scale.Rate.mul
#print axioms Crossings.Arithmetic.Scale.Rate.max
#print axioms Crossings.Arithmetic.Scale.Rate.le
#print axioms Crossings.Arithmetic.Scale.Rate.upper
#print axioms Crossings.Arithmetic.Scale.Rate.lower
#print axioms Crossings.Arithmetic.Scale.Rate.bdd
#print axioms Crossings.Arithmetic.Scale.Rate.squeeze
#print axioms Crossings.Arithmetic.Scale.rate_const
#print axioms Crossings.Arithmetic.Scale.rate_self
#print axioms Crossings.Arithmetic.Scale.Bdd.mono
#print axioms Crossings.Arithmetic.Scale.Bdd.add
#print axioms Crossings.Arithmetic.Scale.Bdd.rate_abs
#print axioms Crossings.Arithmetic.Scale.Bdd.rate
#print axioms Crossings.Arithmetic.Scale.rate_sum
#print axioms Crossings.Arithmetic.Scale.Rate.tendsto
#print axioms Crossings.Arithmetic.Scale.Rate.abs
#print axioms Crossings.Arithmetic.Scale.Rate.bdd_abs
#print axioms Crossings.Arithmetic.Scale.Bdd.congr

-- Crossings.Arithmetic.Local
#print axioms Crossings.Arithmetic.la_zero
#print axioms Crossings.Arithmetic.la_one
#print axioms Crossings.Arithmetic.la_pos
#print axioms Crossings.Arithmetic.la_nonneg
#print axioms Crossings.Arithmetic.la_neg
#print axioms Crossings.Arithmetic.la_mul
#print axioms Crossings.Arithmetic.la_div
#print axioms Crossings.Arithmetic.la_pow
#print axioms Crossings.Arithmetic.la_add
#print axioms Crossings.Arithmetic.la_triangle
#print axioms Crossings.Arithmetic.lv
#print axioms Crossings.Arithmetic.lp
#print axioms Crossings.Arithmetic.lv_zero
#print axioms Crossings.Arithmetic.lv_one
#print axioms Crossings.Arithmetic.lv_neg
#print axioms Crossings.Arithmetic.lv_mul
#print axioms Crossings.Arithmetic.lv_div
#print axioms Crossings.Arithmetic.lv_inv
#print axioms Crossings.Arithmetic.lv_pow
#print axioms Crossings.Arithmetic.lp_nonneg
#print axioms Crossings.Arithmetic.lp_mul
#print axioms Crossings.Arithmetic.lv_nat_inf
#print axioms Crossings.Arithmetic.lv_p_self
#print axioms Crossings.Arithmetic.lv_p_other
#print axioms Crossings.Arithmetic.ev_mem
#print axioms Crossings.Arithmetic.product_nat
#print axioms Crossings.Arithmetic.product_int
#print axioms Crossings.Arithmetic.product_formula
#print axioms Crossings.Arithmetic.lv_finite
#print axioms Crossings.Arithmetic.lv_int
#print axioms Crossings.Arithmetic.lv_nat
#print axioms Crossings.Arithmetic.lp_fin
#print axioms Crossings.Arithmetic.lp_inf
#print axioms Crossings.Arithmetic.height_formula
#print axioms Crossings.Arithmetic.part_height_le
#print axioms Crossings.Arithmetic.lv_le
#print axioms Crossings.Arithmetic.abs_lv_le
#print axioms Crossings.Arithmetic.la_lp
#print axioms Crossings.Arithmetic.lp_le_of_la
#print axioms Crossings.Arithmetic.lp_add
#print axioms Crossings.Arithmetic.lv_add
#print axioms Crossings.Arithmetic.tail
#print axioms Crossings.Arithmetic.tail_nonneg
#print axioms Crossings.Arithmetic.tail_le
#print axioms Crossings.Arithmetic.tail_eq
#print axioms Crossings.Arithmetic.tail_mul
#print axioms Crossings.Arithmetic.tail_add

-- Crossings.Arithmetic.Primitive
#print axioms Crossings.Arithmetic.Primitive
#print axioms Crossings.Arithmetic.exists_primitive
#print axioms Crossings.Arithmetic.Primitive.max_log
#print axioms Crossings.Arithmetic.Primitive.cost_primitive
#print axioms Crossings.Arithmetic.Primitive.norm_bound
#print axioms Crossings.Arithmetic.qForm
#print axioms Crossings.Arithmetic.Primitive.ev
#print axioms Crossings.Arithmetic.Primitive.formula

-- Crossings.Arithmetic.Products
#print axioms Crossings.Arithmetic.Pr
#print axioms Crossings.Arithmetic.Exp
#print axioms Crossings.Arithmetic.powRat
#print axioms Crossings.Arithmetic.pwr
#print axioms Crossings.Arithmetic.prodRat
#print axioms Crossings.Arithmetic.places
#print axioms Crossings.Arithmetic.inf_mem
#print axioms Crossings.Arithmetic.fin_mem
#print axioms Crossings.Arithmetic.Pure
#print axioms Crossings.Arithmetic.powRat_nz
#print axioms Crossings.Arithmetic.prodRat_nz
#print axioms Crossings.Arithmetic.Pure.nz
#print axioms Crossings.Arithmetic.seq_prodRat
#print axioms Crossings.Arithmetic.pure_one
#print axioms Crossings.Arithmetic.Pure.mul
#print axioms Crossings.Arithmetic.Pure.inv
#print axioms Crossings.Arithmetic.Pure.div
#print axioms Crossings.Arithmetic.Pure.mono
#print axioms Crossings.Arithmetic.pure_pwr
#print axioms Crossings.Arithmetic.lv_zpow
#print axioms Crossings.Arithmetic.lv_prod
#print axioms Crossings.Arithmetic.lv_prodRat
#print axioms Crossings.Arithmetic.ht_pwr
#print axioms Crossings.Arithmetic.ht_factor
#print axioms Crossings.Arithmetic.tail_prodRat
#print axioms Crossings.Arithmetic.Scale.pwr_iff
#print axioms Crossings.Arithmetic.Scale.pure_factor
#print axioms Crossings.Arithmetic.Scale.pure_E
#print axioms Crossings.Arithmetic.Scale.pure_su
#print axioms Crossings.Arithmetic.Growth.finite_sum
#print axioms Crossings.Arithmetic.Growth.closed
#print axioms Crossings.Arithmetic.split_pow
#print axioms Crossings.Arithmetic.small_residue
#print axioms Crossings.Arithmetic.Scale.closed_small
#print axioms Crossings.Arithmetic.Scale.closed_L
#print axioms Crossings.Arithmetic.Scale.mem_pow
#print axioms Crossings.Arithmetic.Scale.w_pow
#print axioms Crossings.Arithmetic.Scale.divide_pure

-- Crossings.Arithmetic.Roots
#print axioms Crossings.Arithmetic.root_local
#print axioms Crossings.Arithmetic.root_height
#print axioms Crossings.Arithmetic.root_tail
#print axioms Crossings.Arithmetic.integral_eq
#print axioms Crossings.Arithmetic.seqHom
#print axioms Crossings.Arithmetic.seq_sum
#print axioms Crossings.Arithmetic.seq_prod
#print axioms Crossings.Arithmetic.Scale.transfer_root
#print axioms Crossings.Arithmetic.Scale.h_root
#print axioms Crossings.Arithmetic.Scale.E_root
#print axioms Crossings.Arithmetic.Scale.e_root
#print axioms Crossings.Arithmetic.Scale.integral
#print axioms Crossings.Arithmetic.Scale.closed

-- Crossings.Arithmetic.Scaled
#print axioms Crossings.Arithmetic.Scale.Rate.unique
#print axioms Crossings.Arithmetic.Scale.w
#print axioms Crossings.Arithmetic.Scale.w_spec
#print axioms Crossings.Arithmetic.Scale.w_spec'
#print axioms Crossings.Arithmetic.Scale.abs_w_le
#print axioms Crossings.Arithmetic.Scale.w_small
#print axioms Crossings.Arithmetic.Scale.w_zero
#print axioms Crossings.Arithmetic.Scale.w_one
#print axioms Crossings.Arithmetic.Scale.w_mul
#print axioms Crossings.Arithmetic.Scale.w_inv
#print axioms Crossings.Arithmetic.Scale.w_neg
#print axioms Crossings.Arithmetic.Scale.w_div
#print axioms Crossings.Arithmetic.Scale.w_add
#print axioms Crossings.Arithmetic.Scale.lp_spec
#print axioms Crossings.Arithmetic.Scale.w_bound
#print axioms Crossings.Arithmetic.Scale.summable_neg
#print axioms Crossings.Arithmetic.Scale.summable_pos
#print axioms Crossings.Arithmetic.Scale.decomp
#print axioms Crossings.Arithmetic.Scale.summable
#print axioms Crossings.Arithmetic.Scale.E
#print axioms Crossings.Arithmetic.Scale.E_spec
#print axioms Crossings.Arithmetic.Scale.E_spec'
#print axioms Crossings.Arithmetic.Scale.e
#print axioms Crossings.Arithmetic.Scale.E_limit
#print axioms Crossings.Arithmetic.Scale.E_nonneg
#print axioms Crossings.Arithmetic.Scale.e_nonneg
#print axioms Crossings.Arithmetic.Scale.e_le
#print axioms Crossings.Arithmetic.Scale.E_mul
#print axioms Crossings.Arithmetic.Scale.E_add
#print axioms Crossings.Arithmetic.Scale.e_mul
#print axioms Crossings.Arithmetic.Scale.e_add
#print axioms Crossings.Arithmetic.Scale.e_small
#print axioms Crossings.Arithmetic.Scale.O
#print axioms Crossings.Arithmetic.Scale.mem_O
#print axioms Crossings.Arithmetic.Scale.e_inverse
#print axioms Crossings.Arithmetic.Scale.e_inv
#print axioms Crossings.Arithmetic.Scale.zero_rates

-- Crossings.Arithmetic.Transfer
#print axioms Crossings.Arithmetic.ai_iff
#print axioms Crossings.Arithmetic.ai_mono
#print axioms Crossings.Arithmetic.ai_map
#print axioms Crossings.Arithmetic.algebraic_map
#print axioms Crossings.Arithmetic.algebraic_mono
#print axioms Crossings.Arithmetic.ai_iff_all
#print axioms Crossings.Arithmetic.Scale.ai_wide
#print axioms Crossings.Arithmetic.Scale.ai_wideAll
#print axioms Crossings.Arithmetic.Scale.ai_all
#print axioms Crossings.Arithmetic.Scale.singleton_map
#print axioms Crossings.Arithmetic.Scale.algebraic_wide
#print axioms Crossings.Arithmetic.Scale.algebraic_wideAll
#print axioms Crossings.Arithmetic.Scale.unrestricted

-- Crossings.Arithmetic.Transport
#print axioms Crossings.Arithmetic.Scale.grid
#print axioms Crossings.Arithmetic.Scale.grid_free
#print axioms Crossings.Arithmetic.Scale.grid_w
#print axioms Crossings.Arithmetic.Scale.grid_sum
#print axioms Crossings.Arithmetic.Scale.grid_mem
#print axioms Crossings.Arithmetic.Scale.grid_cost
#print axioms Crossings.Arithmetic.Scale.low_w
#print axioms Crossings.Arithmetic.Scale.transport

-- Crossings.Arithmetic.Units
#print axioms Crossings.Arithmetic.Scale.E_le
#print axioms Crossings.Arithmetic.Scale.E_anti
#print axioms Crossings.Arithmetic.Scale.e_le_E
#print axioms Crossings.Arithmetic.Scale.E_small
#print axioms Crossings.Arithmetic.Scale.E_inv
#print axioms Crossings.Arithmetic.Scale.SU
#print axioms Crossings.Arithmetic.Scale.SU.mono
#print axioms Crossings.Arithmetic.Scale.SU.mem
#print axioms Crossings.Arithmetic.Scale.SU.balance
#print axioms Crossings.Arithmetic.Scale.SU.outside
#print axioms Crossings.Arithmetic.Scale.SU.criterion
#print axioms Crossings.Arithmetic.Scale.SU.inv
#print axioms Crossings.Arithmetic.Scale.SU.mul
#print axioms Crossings.Arithmetic.Scale.SU.div
#print axioms Crossings.Arithmetic.Scale.SU_small
#print axioms Crossings.Arithmetic.Scale.SU_ratio
#print axioms Crossings.Arithmetic.Scale.w_span
#print axioms Crossings.Arithmetic.Scale.unit_sep
#print axioms Crossings.Arithmetic.Scale.units_li
#print axioms Crossings.Arithmetic.Scale.units_min

-- Crossings.AtCrossings
#print axioms Crossings.joint_sampling

-- Crossings.Blocks
#print axioms Crossings.Colour
#print axioms Crossings.Alphabet
#print axioms Crossings.Alphabet.Follows
#print axioms Crossings.Alphabet.unique_next
#print axioms Crossings.Alphabet.equal_start
#print axioms Crossings.Alphabet.continue_match
#print axioms Crossings.Alphabet.fixed_background
#print axioms Crossings.Alphabet.background_coprime
#print axioms Crossings.paint
#print axioms Crossings.paint_copy
#print axioms Crossings.paint_start
#print axioms Crossings.quarters

-- Crossings.Cardinality
#print axioms Crossings.ClassExpansion.ncard_between

-- Crossings.Classes
#print axioms Crossings.finite_separation
#print axioms Crossings.closed_least_fiber
#print axioms Crossings.countable_strata

-- Crossings.ClosedSets
#print axioms Crossings.Uses
#print axioms Crossings.along_path
#print axioms Crossings.Alphabet.RationalPath.unique
#print axioms Crossings.shadow_at_dates
#print axioms Crossings.GoodTimes
#print axioms Crossings.level
#print axioms Crossings.last_crossings_prescribed

-- Crossings.Dates
#print axioms Crossings.duration
#print axioms Crossings.velocity
#print axioms Crossings.Below
#print axioms Crossings.lastDate
#print axioms Crossings.Profile
#print axioms Crossings.duration_large
#print axioms Crossings.last_bound
#print axioms Crossings.last_limit
#print axioms Crossings.ObservedShadow
#print axioms Crossings.cut
#print axioms Crossings.tiny_at_last

-- Crossings.Denominators
#print axioms Crossings.Alphabet.RationalPath
#print axioms Crossings.Alphabet.clear_path
#print axioms Crossings.Alphabet.reverse_bound
#print axioms Crossings.Alphabet.combine_coprime
#print axioms Crossings.Alphabet.common_odd_denominator
#print axioms Crossings.Alphabet.integer_witness

-- Crossings.Estimates
#print axioms Crossings.pack_cancel
#print axioms Crossings.even_gain
#print axioms Crossings.speed_gain
#print axioms Crossings.clock_trade
#print axioms Crossings.better_clock
#print axioms Crossings.ordinary_clock

-- Crossings.Euler
#print axioms Crossings.Expansion
#print axioms Crossings.Expansion.finite_weights
#print axioms Crossings.Expansion.split_weights
#print axioms Crossings.recover_from_boxes

-- Crossings.External
#print axioms Crossings.External.Place
#print axioms Crossings.External.localAbs
#print axioms Crossings.External.Forms
#print axioms Crossings.External.evalForm
#print axioms Crossings.External.localProduct
#print axioms Crossings.External.supHeight
#print axioms Crossings.External.Schlickewei
#print axioms Crossings.External.no_exponential_saving
#print axioms Crossings.External.NewtonPuiseux
#print axioms Crossings.External.NewtonPuiseux.split_monic
#print axioms Crossings.External.simultaneous_branches

-- Crossings.Finite.Balance
#print axioms Crossings.Finite.odds
#print axioms Crossings.Finite.runs
#print axioms Crossings.Finite.mem_odds
#print axioms Crossings.Finite.mem_runs
#print axioms Crossings.Finite.odds_sub
#print axioms Crossings.Finite.runs_sub
#print axioms Crossings.Finite.odds_le
#print axioms Crossings.Finite.runs_le
#print axioms Crossings.Finite.odds_succ
#print axioms Crossings.Finite.runs_succ
#print axioms Crossings.Finite.internal_pairs
#print axioms Crossings.Finite.runs_many
#print axioms Crossings.Finite.runs_mass
#print axioms Crossings.Finite.runs_extra
#print axioms Crossings.Finite.runs_full_mass
#print axioms Crossings.Finite.rounding
#print axioms Crossings.Finite.rounding_pos
#print axioms Crossings.Finite.rounding_ratio
#print axioms Crossings.Finite.rounding_le
#print axioms Crossings.Finite.rounding_mono
#print axioms Crossings.Finite.rounding_sum
#print axioms Crossings.Finite.correction
#print axioms Crossings.Finite.correction_range
#print axioms Crossings.Finite.correction_sum
#print axioms Crossings.Finite.odd_gain
#print axioms Crossings.Finite.even_gain
#print axioms Crossings.Finite.balance
#print axioms Crossings.Finite.balance_lower
#print axioms Crossings.Finite.balance_upper
#print axioms Crossings.Finite.bits_small
#print axioms Crossings.Finite.DistinctWindows
#print axioms Crossings.Finite.abundance
#print axioms Crossings.Finite.gamma_pos
#print axioms Crossings.Finite.abundance_pos
#print axioms Crossings.Finite.DistinctWindows.grows
#print axioms Crossings.Finite.DistinctWindows.tall
#print axioms Crossings.Finite.DistinctWindows.upper
#print axioms Crossings.Finite.DistinctWindows.low_odd
#print axioms Crossings.Finite.DistinctWindows.many
#print axioms Crossings.Finite.DistinctWindows.odd_limit

-- Crossings.Finite.Bernoulli
#print axioms Crossings.Finite.Bernoulli
#print axioms Crossings.Finite.piece
#print axioms Crossings.Finite.Bernoulli.fiber
#print axioms Crossings.Finite.Bernoulli.piece_le
#print axioms Crossings.Finite.Bernoulli.ident
#print axioms Crossings.Finite.Bernoulli.strong
#print axioms Crossings.Finite.Bernoulli.piece_small
#print axioms Crossings.Finite.piece_decay
#print axioms Crossings.Finite.occurrence
#print axioms Crossings.Finite.Bernoulli.occurrence_le
#print axioms Crossings.Finite.exp_summable
#print axioms Crossings.Finite.Bernoulli.avoid
#print axioms Crossings.Finite.AvoidsLong
#print axioms Crossings.Finite.Bernoulli.clean
#print axioms Crossings.Finite.Bernoulli.typical

-- Crossings.Finite.Block
#print axioms Crossings.Finite.Clock
#print axioms Crossings.Finite.Clock.w
#print axioms Crossings.Finite.Clock.ok
#print axioms Crossings.Finite.Clock.bounded
#print axioms Crossings.Finite.Clock.upper
#print axioms Crossings.Finite.Clock.ok_mono
#print axioms Crossings.Finite.Clock.w_shift
#print axioms Crossings.Finite.Clock.ok_shift
#print axioms Crossings.Finite.Clock.charges
#print axioms Crossings.Finite.heights
#print axioms Crossings.Finite.local_window
#print axioms Crossings.Finite.local_min
#print axioms Crossings.Finite.PointLaw.local_density
#print axioms Crossings.Finite.PointLaw.block

-- Crossings.Finite.Cluster
#print axioms Crossings.Finite.cluster
#print axioms Crossings.Finite.cluster_closed
#print axioms Crossings.Finite.cluster_sub
#print axioms Crossings.Finite.cluster_compact
#print axioms Crossings.Finite.cluster_count
#print axioms Crossings.Finite.cells
#print axioms Crossings.Finite.cells_mem
#print axioms Crossings.Finite.cells_event
#print axioms Crossings.Finite.residual_count
#print axioms Crossings.Finite.PointLaw.cluster_cover

-- Crossings.Finite.Collision
#print axioms Crossings.Finite.FullFormat.four_terms
#print axioms Crossings.Finite.FullFormat.bad_collision
#print axioms Crossings.Finite.exactCount_few

-- Crossings.Finite.Criterion
#print axioms Crossings.Finite.frequency_open
#print axioms Crossings.Finite.openAverage
#print axioms Crossings.Finite.open_criterion
#print axioms Crossings.Finite.Signed
#print axioms Crossings.Finite.Described
#print axioms Crossings.Finite.descriptions
#print axioms Crossings.Finite.Described.bad
#print axioms Crossings.Finite.describe_count
#print axioms Crossings.Finite.describe_le
#print axioms Crossings.Finite.PointLaw.few_described
#print axioms Crossings.Finite.line
#print axioms Crossings.Finite.linear_match
#print axioms Crossings.Finite.minima
#print axioms Crossings.Finite.finite_linear_cover
#print axioms Crossings.Finite.cycle_same_word
#print axioms Crossings.Finite.cycle_finite_period
#print axioms Crossings.Finite.cycle_finite_short
#print axioms Crossings.Finite.PointLaw.cycle_criterion
#print axioms Crossings.Finite.PointLaw.primitive_cycles

-- Crossings.Finite.Cycles
#print axioms Crossings.Finite.MinCycle
#print axioms Crossings.Finite.MinCycle.closes
#print axioms Crossings.Finite.MinCycle.distinct
#print axioms Crossings.Finite.MinCycle.log_ratio
#print axioms Crossings.Finite.MinCycle.ratio
#print axioms Crossings.Finite.log_twice
#print axioms Crossings.Finite.ProductGap.small
#print axioms Crossings.Finite.ProductGap.cycles

-- Crossings.Finite.Encoding
#print axioms Crossings.Finite.shared
#print axioms Crossings.Finite.shared_card
#print axioms Crossings.Finite.shared_cover
#print axioms Crossings.Finite.addIndex
#print axioms Crossings.Finite.addIndex_sum
#print axioms Crossings.Finite.addIndex_prod
#print axioms Crossings.Finite.unpack
#print axioms Crossings.Finite.pack
#print axioms Crossings.Finite.Equation
#print axioms Crossings.Finite.Equation.low
#print axioms Crossings.Finite.Equation.coeff
#print axioms Crossings.Finite.Equation.poly
#print axioms Crossings.Finite.Equation.eval_poly
#print axioms Crossings.Finite.Equation.nonzero
#print axioms Crossings.Finite.Equation.slots
#print axioms Crossings.Finite.Test.equation
#print axioms Crossings.Finite.bad_iff_equation
#print axioms Crossings.Finite.best_vector
#print axioms Crossings.Finite.Mode.vector_min
#print axioms Crossings.Finite.share_vector
#print axioms Crossings.Finite.Tested
#print axioms Crossings.Finite.passed_iff
#print axioms Crossings.Finite.robust_equations
#print axioms Crossings.Finite.minimum_budget

-- Crossings.Finite.Examples
#print axioms Crossings.Finite.odd_prefix
#print axioms Crossings.Finite.odd_prefix_step
#print axioms Crossings.Finite.odd_prefix_height
#print axioms Crossings.Finite.pow_two_bits
#print axioms Crossings.Finite.all_odd_minimum
#print axioms Crossings.Finite.all_odd_endpoint
#print axioms Crossings.Finite.gamma_double
#print axioms Crossings.Finite.threeQuarters
#print axioms Crossings.Finite.three_quarters
#print axioms Crossings.Finite.smallPrimes
#print axioms Crossings.Finite.small_primes
#print axioms Crossings.Finite.boundary_test
#print axioms Crossings.Finite.seven_states
#print axioms Crossings.Finite.seven_example

-- Crossings.Finite.Fraction
#print axioms Crossings.Finite.share
#print axioms Crossings.Finite.share_nonneg
#print axioms Crossings.Finite.share_le
#print axioms Crossings.Finite.share_one
#print axioms Crossings.Finite.share_inf
#print axioms Crossings.Finite.root
#print axioms Crossings.Finite.root_pow
#print axioms Crossings.Finite.root_mono
#print axioms Crossings.Finite.root_nonneg
#print axioms Crossings.Finite.root_one
#print axioms Crossings.Finite.share_lower
#print axioms Crossings.Finite.shortcutShare
#print axioms Crossings.Finite.allShare
#print axioms Crossings.Finite.oddShare
#print axioms Crossings.Finite.ordinaryShare
#print axioms Crossings.Finite.Selection
#print axioms Crossings.Finite.PointLaw.selection
#print axioms Crossings.Finite.Selection.length_pos
#print axioms Crossings.Finite.Selection.events_pos
#print axioms Crossings.Finite.Selection.bounds
#print axioms Crossings.Finite.Selection.shortcut_estimate
#print axioms Crossings.Finite.Selection.ordinary_estimate
#print axioms Crossings.Finite.Selection.retained
#print axioms Crossings.Finite.Selection.fraction
#print axioms Crossings.Finite.PointLaw.shortcycles
#print axioms Crossings.Finite.PointLaw.three_samples

-- Crossings.Finite.Grid
#print axioms Crossings.Finite.compact_tendsto
#print axioms Crossings.Finite.compact_uniform
#print axioms Crossings.Finite.compact_for_ae
#print axioms Crossings.Finite.floor_limit
#print axioms Crossings.Finite.cell
#print axioms Crossings.Finite.cell_mass
#print axioms Crossings.Finite.cell_cover
#print axioms Crossings.Finite.grid_compact
#print axioms Crossings.Finite.cube
#print axioms Crossings.Finite.cube_eq
#print axioms Crossings.Finite.cube_mass
#print axioms Crossings.Finite.cube_measurable
#print axioms Crossings.Finite.cube_finite
#print axioms Crossings.Finite.grid_ae
#print axioms Crossings.Finite.grid_one
#print axioms Crossings.Finite.grid_number

-- Crossings.Finite.Laws
#print axioms Crossings.Finite.LimitLaw
#print axioms Crossings.Finite.Lawful
#print axioms Crossings.Finite.LimitLaw.levels
#print axioms Crossings.Finite.LimitLaw.dates
#print axioms Crossings.Finite.LimitLaw.levelMass
#print axioms Crossings.Finite.LimitLaw.dateMass
#print axioms Crossings.Finite.LimitLaw.minimax
#print axioms Crossings.Finite.LimitLaw.speed
#print axioms Crossings.Finite.Lawful.levels
#print axioms Crossings.Finite.Lawful.dates
#print axioms Crossings.Finite.Lawful.shortfinite
#print axioms Crossings.Finite.Lawful.speed_limit
#print axioms Crossings.Finite.Lawful.speed
#print axioms Crossings.Finite.Lawful.full
#print axioms Crossings.Finite.discounted_time
#print axioms Crossings.Finite.DiscountLaw
#print axioms Crossings.Finite.starts
#print axioms Crossings.Finite.startWords
#print axioms Crossings.Finite.DiscountLaw.levels
#print axioms Crossings.Finite.DiscountLaw.dates
#print axioms Crossings.Finite.DiscountLaw.shortfinite
#print axioms Crossings.Finite.DiscountLaw.speed

-- Crossings.Finite.Lift
#print axioms Crossings.Finite.select_eventually
#print axioms Crossings.Finite.freeze
#print axioms Crossings.Finite.Sky
#print axioms Crossings.Finite.up
#print axioms Crossings.Finite.up_eq
#print axioms Crossings.Finite.up_zero
#print axioms Crossings.Finite.up_ne
#print axioms Crossings.Finite.up_mul
#print axioms Crossings.Finite.up_add
#print axioms Crossings.Finite.up_sum
#print axioms Crossings.Finite.up_prod
#print axioms Crossings.Finite.Test.sa
#print axioms Crossings.Finite.Allowed
#print axioms Crossings.Finite.Allowed.coefficient
#print axioms Crossings.Finite.Test.poly_lift
#print axioms Crossings.Finite.Allowed.no_poly
#print axioms Crossings.Finite.bad_transfer

-- Crossings.Finite.Linear
#print axioms Crossings.Finite.FullFormat
#print axioms Crossings.Finite.FullFormat.primes
#print axioms Crossings.Finite.FullFormat.linear
#print axioms Crossings.Finite.FullFormat.bad_along
#print axioms Crossings.Finite.blocked
#print axioms Crossings.Finite.exactCount_le_unblocked
#print axioms Crossings.Finite.blocked_stable

-- Crossings.Finite.Marker
#print axioms Crossings.Finite.coords
#print axioms Crossings.Finite.augmented
#print axioms Crossings.Finite.augmented_card
#print axioms Crossings.Finite.augmented_eq
#print axioms Crossings.Finite.Fixed
#print axioms Crossings.Finite.Fixed.mono
#print axioms Crossings.Finite.Probe
#print axioms Crossings.Finite.Probe.mono
#print axioms Crossings.Finite.injectPair
#print axioms Crossings.Finite.Mark
#print axioms Crossings.Finite.Mark.mono
#print axioms Crossings.Finite.replaceOn
#print axioms Crossings.Finite.Test.first_zero
#print axioms Crossings.Finite.Bad.probe
#print axioms Crossings.Finite.marker_detect

-- Crossings.Finite.MarkerField
#print axioms Crossings.Finite.rebase
#print axioms Crossings.Finite.rebase_shortcut
#print axioms Crossings.Finite.nv
#print axioms Crossings.Finite.sv
#print axioms Crossings.Finite.xv
#print axioms Crossings.Finite.Known
#print axioms Crossings.Finite.Allowed.known
#print axioms Crossings.Finite.Allowed.jump
#print axioms Crossings.Finite.Known.close
#print axioms Crossings.Finite.Allowed.fixed
#print axioms Crossings.Finite.Allowed.no_probe
#print axioms Crossings.Finite.shear_independent
#print axioms Crossings.Finite.stat
#print axioms Crossings.Finite.joint
#print axioms Crossings.Finite.joint_eq
#print axioms Crossings.Finite.Allowed.move_state
#print axioms Crossings.Finite.Allowed.move_pair
#print axioms Crossings.Finite.Independent.not_mark
#print axioms Crossings.Finite.PointLaw.not_mark

-- Crossings.Finite.Mass
#print axioms Crossings.Finite.mass
#print axioms Crossings.Finite.Bounded
#print axioms Crossings.Finite.Bounded.nn
#print axioms Crossings.Finite.mass_mono
#print axioms Crossings.Finite.mass_nonneg
#print axioms Crossings.Finite.mass_union
#print axioms Crossings.Finite.mass_le
#print axioms Crossings.Finite.card_le_mass
#print axioms Crossings.Finite.extra
#print axioms Crossings.Finite.extra_le
#print axioms Crossings.Finite.mass_Ico
#print axioms Crossings.Finite.extra_lipschitz
#print axioms Crossings.Finite.stock
#print axioms Crossings.Finite.density
#print axioms Crossings.Finite.stock_date
#print axioms Crossings.Finite.stock_lim
#print axioms Crossings.Finite.density_lim
#print axioms Crossings.Finite.cellMass
#print axioms Crossings.Finite.increment
#print axioms Crossings.Finite.cellMass_lim
#print axioms Crossings.Finite.cells_le
#print axioms Crossings.Finite.density_selected
#print axioms Crossings.Finite.Charges
#print axioms Crossings.Finite.gaps_increment
#print axioms Crossings.Finite.density_bound

-- Crossings.Finite.Minimax
#print axioms Crossings.Finite.Common.local_value
#print axioms Crossings.Finite.Common.finite_list
#print axioms Crossings.Finite.levels_lim
#print axioms Crossings.Finite.blocked_lower
#print axioms Crossings.Finite.Mode.F_upper
#print axioms Crossings.Finite.Mode.inner_lower
#print axioms Crossings.Finite.Mode.outer_upper
#print axioms Crossings.Finite.Mode.minimax

-- Crossings.Finite.Minimum
#print axioms Crossings.Finite.best
#print axioms Crossings.Finite.best_attained
#print axioms Crossings.Finite.best_le
#print axioms Crossings.Finite.best_mono
#print axioms Crossings.Finite.StateLevels
#print axioms Crossings.Finite.Levels.state
#print axioms Crossings.Finite.StateLevels.mono
#print axioms Crossings.Finite.StateLevels.exact
#print axioms Crossings.Finite.Mode
#print axioms Crossings.Finite.Mode.count
#print axioms Crossings.Finite.Mode.antitone
#print axioms Crossings.Finite.Mode.sandwich
#print axioms Crossings.Finite.Mode.bound
#print axioms Crossings.Finite.Mode.rate
#print axioms Crossings.Finite.Mode.rate_bound
#print axioms Crossings.Finite.Mode.rate_mono
#print axioms Crossings.Finite.Mode.F
#print axioms Crossings.Finite.Mode.inner
#print axioms Crossings.Finite.Mode.F_lim
#print axioms Crossings.Finite.Mode.F_mono
#print axioms Crossings.Finite.Mode.F_bdd
#print axioms Crossings.Finite.Mode.F_le_inner
#print axioms Crossings.Finite.Mode.inner_lim
#print axioms Crossings.Finite.Mode.inner_anti
#print axioms Crossings.Finite.Mode.inner_nonneg
#print axioms Crossings.Finite.Mode.outer_lim
#print axioms Crossings.Finite.diagonal
#print axioms Crossings.Finite.Mode.low_witness

-- Crossings.Finite.Observation
#print axioms Crossings.Finite.px
#print axioms Crossings.Finite.ps
#print axioms Crossings.Finite.Point
#print axioms Crossings.Finite.shortcut
#print axioms Crossings.Finite.states
#print axioms Crossings.Finite.pairs
#print axioms Crossings.Finite.Format
#print axioms Crossings.Finite.Pass
#print axioms Crossings.Finite.Pass.mono
#print axioms Crossings.Finite.Moves
#print axioms Crossings.Finite.hits
#print axioms Crossings.Finite.Reaches
#print axioms Crossings.Finite.Robust
#print axioms Crossings.Finite.Dates
#print axioms Crossings.Finite.Levels
#print axioms Crossings.Finite.Exact
#print axioms Crossings.Finite.levels
#print axioms Crossings.Finite.mem_levels
#print axioms Crossings.Finite.tuples
#print axioms Crossings.Finite.mem_tuples
#print axioms Crossings.Finite.card_tuples
#print axioms Crossings.Finite.number
#print axioms Crossings.Finite.number_le
#print axioms Crossings.Finite.number_mono
#print axioms Crossings.Finite.levelCount
#print axioms Crossings.Finite.exactCount
#print axioms Crossings.Finite.dateCount
#print axioms Crossings.Finite.scaledCount
#print axioms Crossings.Finite.bitMin
#print axioms Crossings.Finite.Band

-- Crossings.Finite.Ordinary
#print axioms Crossings.Finite.ordinaryStep
#print axioms Crossings.Finite.offset
#print axioms Crossings.Finite.offset_succ
#print axioms Crossings.Finite.offset_zero
#print axioms Crossings.Finite.offset_strict
#print axioms Crossings.Finite.offset_exists
#print axioms Crossings.Finite.project
#print axioms Crossings.Finite.project_spec
#print axioms Crossings.Finite.project_lt
#print axioms Crossings.Finite.project_at
#print axioms Crossings.Finite.project_after
#print axioms Crossings.Finite.project_cases
#print axioms Crossings.Finite.project_mono
#print axioms Crossings.Finite.project_lip
#print axioms Crossings.Finite.ordinary
#print axioms Crossings.Finite.ordinary_at
#print axioms Crossings.Finite.ordinary_after
#print axioms Crossings.Finite.ordinary_offset
#print axioms Crossings.Finite.ordinary_n
#print axioms Crossings.Finite.lifts
#print axioms Crossings.Finite.mem_lifts
#print axioms Crossings.Finite.lift_card
#print axioms Crossings.Finite.lift_size
#print axioms Crossings.Finite.lift_sub
#print axioms Crossings.Finite.lifts_range
#print axioms Crossings.Finite.attached_height
#print axioms Crossings.Finite.ordinary_height
#print axioms Crossings.Finite.ordinary_jump
#print axioms Crossings.Finite.ordinary_projects
#print axioms Crossings.Finite.Effective.ordinary_count

-- Crossings.Finite.Payment
#print axioms Crossings.Finite.cumulative
#print axioms Crossings.Finite.segment
#print axioms Crossings.Finite.cumulative_diff
#print axioms Crossings.Finite.cumulative_end
#print axioms Crossings.Finite.cumulative_start
#print axioms Crossings.Finite.run_shift
#print axioms Crossings.Finite.Clock.fee
#print axioms Crossings.Finite.Clock.discount
#print axioms Crossings.Finite.Clock.account
#print axioms Crossings.Finite.Clock.settle
#print axioms Crossings.Finite.Clock.finish
#print axioms Crossings.Finite.Clock.discharge
#print axioms Crossings.Finite.block_compare
#print axioms Crossings.Finite.allowance
#print axioms Crossings.Finite.PointLaw.global
#print axioms Crossings.Finite.short_card
#print axioms Crossings.Finite.flagged
#print axioms Crossings.Finite.Clean
#print axioms Crossings.Finite.saturation
#print axioms Crossings.Finite.PointLaw.survivors

-- Crossings.Finite.PointLaw
#print axioms Crossings.Finite.PointLaw
#print axioms Crossings.Finite.ProductGap

-- Crossings.Finite.Prefix
#print axioms Crossings.Finite.px_pos
#print axioms Crossings.Finite.px_ne
#print axioms Crossings.Finite.px_zero
#print axioms Crossings.Finite.ps_zero
#print axioms Crossings.Finite.px_add
#print axioms Crossings.Finite.ps_add
#print axioms Crossings.Finite.ps_word
#print axioms Crossings.Finite.along_eq
#print axioms Crossings.Finite.along_prefix
#print axioms Crossings.Finite.along_height
#print axioms Crossings.Finite.px_height
#print axioms Crossings.Finite.ratio_height
#print axioms Crossings.Finite.shift_height
#print axioms Crossings.Finite.Jump
#print axioms Crossings.Finite.cost
#print axioms Crossings.Finite.cost_pos
#print axioms Crossings.Finite.shortcut_jump
#print axioms Crossings.Finite.Jump.mono
#print axioms Crossings.Finite.Jump.refl
#print axioms Crossings.Finite.Jump.trans
#print axioms Crossings.Finite.attached
#print axioms Crossings.Finite.attached_jump

-- Crossings.Finite.Random
#print axioms Crossings.Finite.Representative
#print axioms Crossings.Finite.representative_unique
#print axioms Crossings.Finite.Representative.subword
#print axioms Crossings.Finite.Representative.error
#print axioms Crossings.Finite.Representative.start
#print axioms Crossings.Finite.Representative.noword
#print axioms Crossings.Finite.rise
#print axioms Crossings.Finite.positive_drift
#print axioms Crossings.Finite.minimum_bound
#print axioms Crossings.Finite.random_rise
#print axioms Crossings.Finite.bandLevels
#print axioms Crossings.Finite.full_band
#print axioms Crossings.Finite.bandLevels_lim
#print axioms Crossings.Finite.worstLevels
#print axioms Crossings.Finite.worstLevels_le
#print axioms Crossings.Finite.typical_lower
#print axioms Crossings.Finite.typical_rate
#print axioms Crossings.Finite.typical_fraction
#print axioms Crossings.Finite.Lawful.random

-- Crossings.Finite.Records
#print axioms Crossings.Finite.loading
#print axioms Crossings.Finite.loading_big
#print axioms Crossings.Finite.loading_pos
#print axioms Crossings.Finite.allowance_height
#print axioms Crossings.Finite.allowance_jump
#print axioms Crossings.Finite.levelAt_bound
#print axioms Crossings.Finite.shortcut_projects
#print axioms Crossings.Finite.scaled_mono
#print axioms Crossings.Finite.Effective.shortcut_count
#print axioms Crossings.Finite.mass_gamma
#print axioms Crossings.Finite.mass_delete
#print axioms Crossings.Finite.Enlarged
#print axioms Crossings.Finite.records_enlarged
#print axioms Crossings.Finite.before_records
#print axioms Crossings.Finite.Enlarged.start
#print axioms Crossings.Finite.RecordsBound
#print axioms Crossings.Finite.records_bound_of_effective
#print axioms Crossings.Finite.PointLaw.records_bound

-- Crossings.Finite.Run
#print axioms Crossings.Finite.IsOdd
#print axioms Crossings.Finite.Twice
#print axioms Crossings.Finite.runWeight
#print axioms Crossings.Finite.run_bounded
#print axioms Crossings.Finite.extra_zero
#print axioms Crossings.Finite.extra_succ
#print axioms Crossings.Finite.extra_mono
#print axioms Crossings.Finite.bit_nonodd
#print axioms Crossings.Finite.bit_pair
#print axioms Crossings.Finite.run_gain
#print axioms Crossings.Finite.run_gap
#print axioms Crossings.Finite.stock_zero
#print axioms Crossings.Finite.run_gap_limit
#print axioms Crossings.Finite.run_charges

-- Crossings.Finite.RunSpeed
#print axioms Crossings.Finite.inputs
#print axioms Crossings.Finite.output
#print axioms Crossings.Finite.checkWord
#print axioms Crossings.Finite.size_le_iff
#print axioms Crossings.Finite.checkWord_iff
#print axioms Crossings.Finite.RunBound
#print axioms Crossings.Finite.ShortRuns
#print axioms Crossings.Finite.RunBound.short
#print axioms Crossings.Finite.nonodd_step
#print axioms Crossings.Finite.RunBound.even_blocks
#print axioms Crossings.Finite.RunBound.even_count
#print axioms Crossings.Finite.ShortRuns.word_bound
#print axioms Crossings.Finite.run_speed
#print axioms Crossings.Finite.run_two
#print axioms Crossings.Finite.Lawful.short_runs
#print axioms Crossings.Finite.DiscountLaw.short_runs
#print axioms Crossings.Finite.NoLong.mono
#print axioms Crossings.Finite.DiscountLaw.full

-- Crossings.Finite.Shell
#print axioms Crossings.Finite.elapsed
#print axioms Crossings.Finite.Gradual
#print axioms Crossings.Finite.levelAt
#print axioms Crossings.Finite.iter_pos
#print axioms Crossings.Finite.gradual_levelAt
#print axioms Crossings.Finite.Gradual.pos
#print axioms Crossings.Finite.Gradual.tick
#print axioms Crossings.Finite.Gradual.mono
#print axioms Crossings.Finite.Gradual.logstep
#print axioms Crossings.Finite.Gradual.logdiff
#print axioms Crossings.Finite.Gradual.comparable
#print axioms Crossings.Finite.Gradual.length
#print axioms Crossings.Finite.Gradual.cut
#print axioms Crossings.Finite.Gradual.chain

-- Crossings.Finite.Small
#print axioms Crossings.Finite.remove_small_factor
#print axioms Crossings.Finite.den_prod_lt
#print axioms Crossings.Finite.Solves
#print axioms Crossings.Finite.Solves.diff
#print axioms Crossings.Finite.common_divides
#print axioms Crossings.Finite.common_prefix
#print axioms Crossings.Finite.candidates
#print axioms Crossings.Finite.mem_candidates
#print axioms Crossings.Finite.candidates_card
#print axioms Crossings.Finite.prefixFor
#print axioms Crossings.Finite.small_prefix

-- Crossings.Finite.Speed
#print axioms Crossings.Finite.SmallWord
#print axioms Crossings.Finite.small_word_iff
#print axioms Crossings.Finite.WordBound
#print axioms Crossings.Finite.WordBound.mono
#print axioms Crossings.Finite.NoLong
#print axioms Crossings.Finite.NoLong.bound
#print axioms Crossings.Finite.ShadowValue
#print axioms Crossings.Finite.Common
#print axioms Crossings.Finite.ShadowValue.move
#print axioms Crossings.Finite.ShadowValue.actual
#print axioms Crossings.Finite.small_crossing
#print axioms Crossings.Finite.crossing_speed
#print axioms Crossings.Finite.speed_one
#print axioms Crossings.Finite.speed_endpoint
#print axioms Crossings.Finite.speedHyp
#print axioms Crossings.Finite.speed_bound
#print axioms Crossings.Finite.FullLength
#print axioms Crossings.Finite.speed_full

-- Crossings.Finite.Suffix
#print axioms Crossings.Finite.trough
#print axioms Crossings.Finite.Record
#print axioms Crossings.Finite.records
#print axioms Crossings.Finite.Near
#print axioms Crossings.Finite.suffixWeight
#print axioms Crossings.Finite.trough_zero
#print axioms Crossings.Finite.trough_le
#print axioms Crossings.Finite.trough_attained
#print axioms Crossings.Finite.le_trough
#print axioms Crossings.Finite.trough_end
#print axioms Crossings.Finite.trough_nonneg
#print axioms Crossings.Finite.trough_mono
#print axioms Crossings.Finite.trough_step
#print axioms Crossings.Finite.mem_records
#print axioms Crossings.Finite.Record.at_min
#print axioms Crossings.Finite.Record.near
#print axioms Crossings.Finite.Record.lt
#print axioms Crossings.Finite.records_injective
#print axioms Crossings.Finite.selected_iff
#print axioms Crossings.Finite.record_iff
#print axioms Crossings.Finite.trough_const
#print axioms Crossings.Finite.suffix_range
#print axioms Crossings.Finite.suffix_bounded
#print axioms Crossings.Finite.suffix_extra
#print axioms Crossings.Finite.suffix_extra_end
#print axioms Crossings.Finite.suffix_mass
#print axioms Crossings.Finite.truncate_trough
#print axioms Crossings.Finite.truncate_near
#print axioms Crossings.Finite.truncate_weight
#print axioms Crossings.Finite.trough_lim
#print axioms Crossings.Finite.height_lim
#print axioms Crossings.Finite.suffix_stock
#print axioms Crossings.Finite.near_profile
#print axioms Crossings.Finite.suffix_charges

-- Crossings.Finite.Testing
#print axioms Crossings.Finite.size
#print axioms Crossings.Finite.scale
#print axioms Crossings.Finite.cap
#print axioms Crossings.Finite.Independent
#print axioms Crossings.Finite.Samples
#print axioms Crossings.Finite.eventual_inj
#print axioms Crossings.Finite.Independent.inj_pass
#print axioms Crossings.Finite.Samples.inj
#print axioms Crossings.Finite.Samples.robust
#print axioms Crossings.Finite.scale_grow
#print axioms Crossings.Finite.full_time
#print axioms Crossings.Finite.cap_lim
#print axioms Crossings.Finite.move_lim
#print axioms Crossings.Finite.injective_lim
#print axioms Crossings.Finite.date_stable
#print axioms Crossings.Finite.level_lim
#print axioms Crossings.Finite.level_stable_aux
#print axioms Crossings.Finite.Ends
#print axioms Crossings.Finite.level_inside
#print axioms Crossings.Finite.level_stable
#print axioms Crossings.Finite.date_lower
#print axioms Crossings.Finite.level_lower

-- Crossings.Finite.Tests
#print axioms Crossings.Finite.Test
#print axioms Crossings.Finite.Test.admits
#print axioms Crossings.Finite.Test.value
#print axioms Crossings.Finite.Bad
#print axioms Crossings.Finite.Bad.mono

-- Crossings.Finite.Time
#print axioms Crossings.Finite.bits_nonneg
#print axioms Crossings.Finite.bits_one
#print axioms Crossings.Finite.bits_mono
#print axioms Crossings.Finite.bits_step
#print axioms Crossings.Finite.bits_rates
#print axioms Crossings.Finite.bits_dist
#print axioms Crossings.Finite.bitMin_spec
#print axioms Crossings.Finite.bitMin_le
#print axioms Crossings.Finite.bitMin_nonneg
#print axioms Crossings.Finite.ht_min_eq
#print axioms Crossings.Finite.hits_mono
#print axioms Crossings.Finite.hits_spec
#print axioms Crossings.Finite.hits_lt
#print axioms Crossings.Finite.hits_next
#print axioms Crossings.Finite.hits_odd
#print axioms Crossings.Finite.hits_strict
#print axioms Crossings.Finite.noisy_bracket
#print axioms Crossings.Finite.Reaches.mono
#print axioms Crossings.Finite.Robust.mono
#print axioms Crossings.Finite.Levels.mono
#print axioms Crossings.Finite.Dates.mono
#print axioms Crossings.Finite.Exact.mono
#print axioms Crossings.Finite.Levels.exact
#print axioms Crossings.Finite.levelCount_le_exactCount
#print axioms Crossings.Finite.levels_card
#print axioms Crossings.Finite.Band.left_nonneg
#print axioms Crossings.Finite.Band.width
#print axioms Crossings.Finite.Band.to_left
#print axioms Crossings.Finite.Band.to_right
#print axioms Crossings.Finite.Band.bounded

-- Crossings.Finite.Trade
#print axioms Crossings.Finite.keep_odds
#print axioms Crossings.Finite.keep_count
#print axioms Crossings.Finite.maximumShare
#print axioms Crossings.Finite.maxBound
#print axioms Crossings.Finite.ordinaryBound
#print axioms Crossings.Finite.ThreeClocks
#print axioms Crossings.Finite.Selection.aggregate
#print axioms Crossings.Finite.Selection.trade
#print axioms Crossings.Finite.Selection.high
#print axioms Crossings.Finite.Selection.ordinary
#print axioms Crossings.Finite.Selection.clocks
#print axioms Crossings.Finite.PointLaw.three_clocks
#print axioms Crossings.Finite.DistinctWindows.limit_max
#print axioms Crossings.Finite.DistinctWindows.limit_ordinary
#print axioms Crossings.Finite.approximate_lower
#print axioms Crossings.Finite.PointLaw.terminal_clocks

-- Crossings.Finite.Tuples
#print axioms Crossings.Finite.sum_cover
#print axioms Crossings.Finite.swapAt
#print axioms Crossings.Finite.swapAt_invol
#print axioms Crossings.Finite.slice_count
#print axioms Crossings.Finite.slice_bound
#print axioms Crossings.Finite.many_tuples
#print axioms Crossings.Finite.closeDates
#print axioms Crossings.Finite.close_size
#print axioms Crossings.Finite.close_mem
#print axioms Crossings.Finite.others
#print axioms Crossings.Finite.others_size
#print axioms Crossings.Finite.augmented_mono
#print axioms Crossings.Finite.alarm
#print axioms Crossings.Finite.alarm_slice
#print axioms Crossings.Finite.Projects
#print axioms Crossings.Finite.Projects.failure
#print axioms Crossings.Finite.Projects.bound
#print axioms Crossings.Finite.Projects.count
#print axioms Crossings.Finite.clean_loss
#print axioms Crossings.Finite.pow_sum_lower
#print axioms Crossings.Finite.eliminate_loss
#print axioms Crossings.Finite.Effective
#print axioms Crossings.Finite.PointLaw.select

-- Crossings.Finite.Uniform
#print axioms Crossings.Finite.window_exists
#print axioms Crossings.Finite.bit_min_lim
#print axioms Crossings.Finite.bit_end_lim
#print axioms Crossings.Finite.bit_start_lim
#print axioms Crossings.Finite.ends_mono
#print axioms Crossings.Finite.ends_iff
#print axioms Crossings.Finite.band_ends
#print axioms Crossings.Finite.gain
#print axioms Crossings.Finite.gain_lim
#print axioms Crossings.Finite.gain_pos_lt
#print axioms Crossings.Finite.sequenceTolerance
#print axioms Crossings.Finite.tolerance_pos
#print axioms Crossings.Finite.tolerance_lim
#print axioms Crossings.Finite.LevelMass
#print axioms Crossings.Finite.DateMass
#print axioms Crossings.Finite.LevelHyp
#print axioms Crossings.Finite.DateHyp
#print axioms Crossings.Finite.LevelLimit
#print axioms Crossings.Finite.DateLimit
#print axioms Crossings.Finite.LevelBound
#print axioms Crossings.Finite.DateBound
#print axioms Crossings.Finite.gain_pos_failure
#print axioms Crossings.Finite.uniform_level
#print axioms Crossings.Finite.uniform_date
#print axioms Crossings.Finite.LevelBound.mono
#print axioms Crossings.Finite.DateBound.mono
#print axioms Crossings.Finite.common_tolerance
#print axioms Crossings.Finite.unconditioned
#print axioms Crossings.Finite.endpointHyp
#print axioms Crossings.Finite.shortfinite_of_limits

-- Crossings.Finite.Weights
#print axioms Crossings.Finite.weighted_tuples

-- Crossings.Finite.Witness
#print axioms Crossings.Finite.Test.replace_one
#print axioms Crossings.Finite.Test.grid_witness
#print axioms Crossings.Finite.active_substitution
#print axioms Crossings.Finite.Allowed.active

-- Crossings.Frequency
#print axioms Crossings.Frequency.HasLevel
#print axioms Crossings.Frequency.hit
#print axioms Crossings.Frequency.average
#print axioms Crossings.Frequency.lag
#print axioms Crossings.Frequency.positive
#print axioms Crossings.Frequency.bit_lower
#print axioms Crossings.Frequency.odd_gain
#print axioms Crossings.Frequency.adjacent
#print axioms Crossings.Frequency.two_letters
#print axioms Crossings.Frequency.log_step
#print axioms Crossings.Frequency.accumulated
#print axioms Crossings.Frequency.bounded
#print axioms Crossings.Frequency.lower
#print axioms Crossings.Frequency.after_one
#print axioms Crossings.Frequency.criterion

-- Crossings.Gap.Basic
#print axioms Crossings.Gap.Data.products
#print axioms Crossings.Gap.Data.unit_mem
#print axioms Crossings.Gap.Data.w_one
#print axioms Crossings.Gap.Data.w_neg
#print axioms Crossings.Gap.Data.w_inv
#print axioms Crossings.Gap.Data.w_div
#print axioms Crossings.Gap.Data.w_pow
#print axioms Crossings.Gap.Data.w_zpow
#print axioms Crossings.Gap.Data.w_smul
#print axioms Crossings.Gap.Data.w_prod
#print axioms Crossings.Gap.Data.w_sum
#print axioms Crossings.Gap.Data.total_unit
#print axioms Crossings.Gap.Data.quotient_small

-- Crossings.Gap.BasisSwitch
#print axioms Crossings.Gap.Data.basis_switch
#print axioms Crossings.Gap.Data.cases_range
#print axioms Crossings.Gap.Data.exchange_weight
#print axioms Crossings.Gap.Data.product_cost
#print axioms Crossings.Gap.Data.combination_weight

-- Crossings.Gap.Branch
#print axioms Crossings.Gap.Data.mem_coord_adjoin
#print axioms Crossings.Gap.Data.mem_coord_image
#print axioms Crossings.Gap.Data.chart_operator
#print axioms Crossings.Gap.Data.chart_transport
#print axioms Crossings.Gap.Data.lift_chart
#print axioms Crossings.Gap.Data.Branch
#print axioms Crossings.Gap.Data.branches

-- Crossings.Gap.Characters
#print axioms Crossings.Gap.Data.weights
#print axioms Crossings.Gap.Data.logDer
#print axioms Crossings.Gap.Data.logDer_eq
#print axioms Crossings.Gap.Data.vec_mul
#print axioms Crossings.Gap.Data.vec_pow
#print axioms Crossings.Gap.Data.vec_zpow
#print axioms Crossings.Gap.Data.vec_scale
#print axioms Crossings.Gap.Data.independent_products
#print axioms Crossings.Gap.Data.character_derivation
#print axioms Crossings.Gap.Data.coordinate_forms
#print axioms Crossings.Gap.Data.Diagonal
#print axioms Crossings.Gap.Data.frame_derivations
#print axioms Crossings.Gap.Data.diagonal_integral
#print axioms Crossings.Gap.Data.derivation_adjoin
#print axioms Crossings.Gap.Data.diagonal_base

-- Crossings.Gap.Chart
#print axioms Crossings.Gap.Data.single_sum_nonzero
#print axioms Crossings.Gap.Data.single_independent
#print axioms Crossings.Gap.Data.prod_single_zpow
#print axioms Crossings.Gap.Data.transferred_independent
#print axioms Crossings.Gap.Data.series_independent
#print axioms Crossings.Gap.Data.coordField
#print axioms Crossings.Gap.Data.frameCoord
#print axioms Crossings.Gap.Data.chart_exists
#print axioms Crossings.Gap.Data.chart_laurent
#print axioms Crossings.Gap.Data.chart_coefficient
#print axioms Crossings.Gap.Data.sign
#print axioms Crossings.Gap.Data.sign_ne
#print axioms Crossings.Gap.Data.splitting_chart

-- Crossings.Gap.Conjugates
#print axioms Crossings.Gap.Data.R
#print axioms Crossings.Gap.Data.mem_R
#print axioms Crossings.Gap.Data.algebra_le_O
#print axioms Crossings.Gap.Data.algebra_le_B
#print axioms Crossings.Gap.Data.instFractionRing
#print axioms Crossings.Gap.Data.RtoO
#print axioms Crossings.Gap.Data.instIntegrallyClosed
#print axioms Crossings.Gap.Data.mem_of_integral
#print axioms Crossings.Gap.Data.integral_of_mem
#print axioms Crossings.Gap.Data.integral_iff_mem
#print axioms Crossings.Gap.Data.clear_algebraic
#print axioms Crossings.Gap.Data.embedding_weight
#print axioms Crossings.Gap.Data.conjugate_weight

-- Crossings.Gap.Consequences
#print axioms Crossings.Gap.Data.weightSpace
#print axioms Crossings.Gap.Data.vec_eq_iff
#print axioms Crossings.Gap.Data.weightSpace_derivation
#print axioms Crossings.Gap.Data.frame_laurent_iff
#print axioms Crossings.Arithmetic.Scale.integral_combination
#print axioms Crossings.Arithmetic.Scale.integral_minpoly
#print axioms Crossings.Arithmetic.Scale.integral_conjugate_weight
#print axioms Crossings.Arithmetic.Scale.gap
#print axioms Crossings.Arithmetic.Scale.gap_height
#print axioms Crossings.Arithmetic.Scale.small_integral_bases

-- Crossings.Gap.Data
#print axioms Crossings.Gap.Data

-- Crossings.Gap.DerivExtension
#print axioms Crossings.Gap.extend_algebraic
#print axioms Crossings.Gap.euler_exists

-- Crossings.Gap.Descent
#print axioms Crossings.Gap.Data.euler_monomial
#print axioms Crossings.Gap.Data.frame_stable
#print axioms Crossings.Gap.Data.laurent_constant
#print axioms Crossings.Gap.Data.algebraic_constant
#print axioms Crossings.Gap.Data.joint_descent

-- Crossings.Gap.Differentiation
#print axioms Crossings.Gap.Data.diff_eval
#print axioms Crossings.Gap.Data.diff_implicit
#print axioms Crossings.Gap.Data.diff_implicit_ne
#print axioms Crossings.Gap.Data.diff_zero
#print axioms Crossings.Gap.Data.diff_transport
#print axioms Crossings.Gap.Data.diff_stable
#print axioms Crossings.Gap.Data.diff_constant_coeff
#print axioms Crossings.Gap.Data.diff_on_adjoin
#print axioms Crossings.Gap.Data.diff_zero_adjoin
#print axioms Crossings.Gap.Data.diff_commute
#print axioms Crossings.Gap.Data.diffRestrict
#print axioms Crossings.Gap.Data.coe_diffRestrict

-- Crossings.Gap.Exchange
#print axioms Crossings.Gap.Data.above
#print axioms Crossings.Gap.Data.filtered_exchange
#print axioms Crossings.Gap.Data.shorterr

-- Crossings.Gap.Expansion
#print axioms Crossings.Gap.Data.vectors
#print axioms Crossings.Gap.Data.representative
#print axioms Crossings.Gap.Data.rep_mem
#print axioms Crossings.Gap.Data.rep_vec
#print axioms Crossings.Gap.Data.rep_independent
#print axioms Crossings.Gap.Data.productSpan
#print axioms Crossings.Gap.Data.rep_product
#print axioms Crossings.Gap.Data.product_smul
#print axioms Crossings.Gap.Data.span_products
#print axioms Crossings.Gap.Data.vecIncl
#print axioms Crossings.Gap.Data.term
#print axioms Crossings.Gap.Data.term_rep
#print axioms Crossings.Gap.Data.coeffsLinear
#print axioms Crossings.Gap.Data.coeffs
#print axioms Crossings.Gap.Data.mem_productSpan
#print axioms Crossings.Gap.Data.coeffs_of_mem
#print axioms Crossings.Gap.Data.coeffs_emb
#print axioms Crossings.Gap.Data.coeffs_coe
#print axioms Crossings.Gap.Data.coeffs_add
#print axioms Crossings.Gap.Data.coeffs_sub
#print axioms Crossings.Gap.Data.coeffs_smul
#print axioms Crossings.Gap.Data.coeffs_zero
#print axioms Crossings.Gap.Data.sum_coeffs
#print axioms Crossings.Gap.Data.coeffs_ne
#print axioms Crossings.Gap.Data.term_product
#print axioms Crossings.Gap.Data.term_ne_zero
#print axioms Crossings.Gap.Data.w_term
#print axioms Crossings.Gap.Data.w_coeffs_le
#print axioms Crossings.Gap.Data.coeffs_unit
#print axioms Crossings.Gap.Data.coeffs_eq_zero
#print axioms Crossings.Gap.Data.coeffs_injective
#print axioms Crossings.Gap.Data.w_coeffs_min

-- Crossings.Gap.Factors
#print axioms Crossings.Gap.Data.frame_polynomial
#print axioms Crossings.Gap.Data.descend_minpoly
#print axioms Crossings.Gap.Data.frame_minpoly

-- Crossings.Gap.Integral
#print axioms Crossings.Gap.Data.laurentMon
#print axioms Crossings.Gap.Data.laurentMon_unit
#print axioms Crossings.Gap.Data.laurentMon_independent
#print axioms Crossings.Gap.Data.laurentMon_product
#print axioms Crossings.Gap.Data.mon_div_mon
#print axioms Crossings.Gap.Data.w_option
#print axioms Crossings.Gap.Data.mon_unique
#print axioms Crossings.Gap.Data.frame_coeff
#print axioms Crossings.Gap.Data.frame_laurent
#print axioms Crossings.Gap.Data.span_products_le
#print axioms Crossings.Gap.Data.span_products_base
#print axioms Crossings.Gap.Data.base_iff
#print axioms Crossings.Gap.Data.minpoly_coeff

-- Crossings.Gap.Local
#print axioms Crossings.Gap.Data.trace_error
#print axioms Crossings.Gap.Data.mem_B_mem_extension
#print axioms Crossings.Gap.Data.project_error
#print axioms Crossings.Gap.Data.local_inclusion
#print axioms Crossings.Gap.Data.closed_fiber
#print axioms Crossings.Gap.Data.field_strata

-- Crossings.Gap.Pivots
#print axioms Crossings.Gap.Data.mon
#print axioms Crossings.Gap.Data.mon_add
#print axioms Crossings.Gap.Data.eval_sum
#print axioms Crossings.Gap.Data.pivot_basis
#print axioms Crossings.Gap.Data.degreeBox
#print axioms Crossings.Gap.Data.degreeBox_apply
#print axioms Crossings.Gap.Data.translated_mem
#print axioms Crossings.Gap.Data.reduced_mem
#print axioms Crossings.Gap.Data.finite_basis_bound

-- Crossings.Gap.Preservation
#print axioms Crossings.Gap.Data.jac
#print axioms Crossings.Gap.Data.jac_clears
#print axioms Crossings.Gap.Data.jac_mem
#print axioms Crossings.Gap.Data.jac_deriv_eval
#print axioms Crossings.Gap.Data.jac_squared
#print axioms Crossings.Gap.Data.jac_ne
#print axioms Crossings.Gap.Data.jac_weight
#print axioms Crossings.Gap.Data.jac_cost
#print axioms Crossings.Gap.Data.e_cleared
#print axioms Crossings.Gap.Data.Short
#print axioms Crossings.Gap.Data.preserve

-- Crossings.Gap.Ramification
#print axioms Crossings.Gap.Series.scale_separable
#print axioms Crossings.Gap.Series.single_zpow
#print axioms Crossings.Gap.Series.ramify
#print axioms Crossings.Gap.Series.ramified_splitting

-- Crossings.Gap.Recovery
#print axioms Crossings.Gap.Data.branch_expansion
#print axioms Crossings.Gap.Data.branch_trace
#print axioms Crossings.Gap.Data.frame_recovery
#print axioms Crossings.Gap.Data.frame_inclusion
#print axioms Crossings.Gap.Data.short_eq_bot

-- Crossings.Gap.Separation
#print axioms Crossings.Gap.Data.coeffs_sum
#print axioms Crossings.Gap.Data.coeffs_products
#print axioms Crossings.Gap.Data.project_approximation
#print axioms Crossings.Gap.Data.no_approximation

-- Crossings.Gap.SeriesDerivation
#print axioms Crossings.Gap.Series.twistLinear
#print axioms Crossings.Gap.Series.supp_twist
#print axioms Crossings.Gap.Series.twist_coeff
#print axioms Crossings.Gap.Series.twist
#print axioms Crossings.Gap.Series.coeff_twist
#print axioms Crossings.Gap.Series.twist_single
#print axioms Crossings.Gap.Series.coeff_mul_witness
#print axioms Crossings.Gap.Series.coeffMap
#print axioms Crossings.Gap.Series.coeffMap_apply

-- Crossings.Gap.Strict
#print axioms Crossings.Gap.Data.w_monomial
#print axioms Crossings.Gap.Data.strict_sum
#print axioms Crossings.Gap.Data.strict_smul_sum
#print axioms Crossings.Gap.Data.strict_smul_sub
#print axioms Crossings.Gap.Data.SameLeading
#print axioms Crossings.Gap.Data.sameLeading_one
#print axioms Crossings.Gap.Data.sameLeading_mul
#print axioms Crossings.Gap.Data.sameLeading_pow
#print axioms Crossings.Gap.Data.sameLeading_prod
#print axioms Crossings.Gap.Data.strict_monomial
#print axioms Crossings.Gap.Data.strict_polynomial

-- Crossings.Gap.TraceBounds
#print axioms Crossings.Gap.Data.wRing
#print axioms Crossings.Gap.Data.control_roots
#print axioms Crossings.Gap.Data.meanTrace
#print axioms Crossings.Gap.Data.meanTrace_algebraMap
#print axioms Crossings.Gap.Data.trace_control
#print axioms Crossings.Gap.Data.meanTrace_control
#print axioms Crossings.Gap.Data.project
#print axioms Crossings.Gap.Data.project_mem
#print axioms Crossings.Gap.Data.project_finite

-- Crossings.Gap.TraceModel
#print axioms Crossings.Gap.split_traces
#print axioms Crossings.Gap.trace_coordinates_inj
#print axioms Crossings.Gap.Data.frame_trace
#print axioms Crossings.Gap.Data.integralSpace
#print axioms Crossings.Gap.Data.trace_model

-- Crossings.Gap.Uniform
#print axioms Crossings.Gap.Data.generator_gap
#print axioms Crossings.Gap.Data.gap
#print axioms Crossings.Gap.Data.countable_classes

-- Crossings.Gap.Variables
#print axioms Crossings.Gap.Data.vec
#print axioms Crossings.Gap.Data.vec_prod
#print axioms Crossings.Gap.Data.vec_independent
#print axioms Crossings.Gap.Data.vec_prod_inj
#print axioms Crossings.Gap.Data.algebraic_independent
#print axioms Crossings.Gap.Data.refine_frame
#print axioms Crossings.Gap.Data.lifts

-- Crossings.Gap.Weights
#print axioms Crossings.Gap.Data.mon_ne_zero
#print axioms Crossings.Gap.Data.mon_mem
#print axioms Crossings.Gap.Data.w_mon_add
#print axioms Crossings.Gap.Data.w_mon
#print axioms Crossings.Gap.Data.total_mon
#print axioms Crossings.Gap.Data.box_card
#print axioms Crossings.Gap.Data.top_minimum

-- Crossings.Geometry.Basic
#print axioms Crossings.Geometry.ht
#print axioms Crossings.Geometry.last
#print axioms Crossings.Geometry.even
#print axioms Crossings.Geometry.Lim
#print axioms Crossings.Geometry.Window
#print axioms Crossings.Geometry.Segment
#print axioms Crossings.Geometry.Family
#print axioms Crossings.Geometry.Packed
#print axioms Crossings.Geometry.weight
#print axioms Crossings.Geometry.len
#print axioms Crossings.Geometry.covered
#print axioms Crossings.Geometry.low
#print axioms Crossings.Geometry.gaps
#print axioms Crossings.Geometry.Budget
#print axioms Crossings.Geometry.Event
#print axioms Crossings.Geometry.IsFσ
#print axioms Crossings.Geometry.BadFsigma
#print axioms Crossings.Geometry.ClassCover
#print axioms Crossings.Geometry.EventData
#print axioms Crossings.Geometry.Window.date
#print axioms Crossings.Geometry.Window.p
#print axioms Crossings.Geometry.Window.h₀
#print axioms Crossings.Geometry.Window.θ
#print axioms Crossings.Geometry.Window.band
#print axioms Crossings.Geometry.Window.I
#print axioms Crossings.Geometry.Window.q
#print axioms Crossings.Geometry.Window.e
#print axioms Crossings.Geometry.Window.removed
#print axioms Crossings.Geometry.Window.G
#print axioms Crossings.Geometry.Window.cap

-- Crossings.Geometry.Budget
#print axioms Crossings.Geometry.Packed.shrink
#print axioms Crossings.Geometry.Window.LevelCost
#print axioms Crossings.Geometry.Window.Link
#print axioms Crossings.Geometry.Window.q_gaps
#print axioms Crossings.Geometry.Window.levelCost_of_start
#print axioms Crossings.Geometry.Window.levelCost
#print axioms Crossings.Geometry.Window.levelCost_discount
#print axioms Crossings.Geometry.Window.e_sum
#print axioms Crossings.Geometry.Window.Speed
#print axioms Crossings.Geometry.Window.speed_sum

-- Crossings.Geometry.Cantor
#print axioms Crossings.Geometry.IsCantor
#print axioms Crossings.Geometry.cantor_range
#print axioms Crossings.Geometry.AllDistinct
#print axioms Crossings.Geometry.cantor_event
#print axioms Crossings.Geometry.time_cantor
#print axioms Crossings.Geometry.Window.atomless_sample
#print axioms Crossings.Geometry.Window.level_cantor

-- Crossings.Geometry.Cover
#print axioms Crossings.Geometry.LocalChords
#print axioms Crossings.Geometry.LocalChords.subset
#print axioms Crossings.Geometry.pack_cell
#print axioms Crossings.Geometry.pack_chords
#print axioms Crossings.Geometry.pack_open
#print axioms Crossings.Geometry.pack_fill
#print axioms Crossings.Geometry.compact_loss
#print axioms Crossings.Geometry.LocalChords.union
#print axioms Crossings.Geometry.loss_union
#print axioms Crossings.Geometry.compact_chords_finite
#print axioms Crossings.Geometry.finite_losses
#print axioms Crossings.Geometry.compact_chords
#print axioms Crossings.Geometry.cover_packed

-- Crossings.Geometry.Crossing
#print axioms Crossings.Geometry.Window.event_for_dates
#print axioms Crossings.Geometry.Window.LastCrossings
#print axioms Crossings.Geometry.Window.last_crossings
#print axioms Crossings.Geometry.Window.RefinedCrossings
#print axioms Crossings.Geometry.Window.refined_crossings
#print axioms Crossings.Geometry.Window.TimeCrossings
#print axioms Crossings.Geometry.Window.time_crossings

-- Crossings.Geometry.Cut
#print axioms Crossings.Geometry.Window.I_le
#print axioms Crossings.Geometry.Window.I_mono
#print axioms Crossings.Geometry.Window.I_last
#print axioms Crossings.Geometry.Window.after_I
#print axioms Crossings.Geometry.Window.I_close
#print axioms Crossings.Geometry.Window.I_lim
#print axioms Crossings.Geometry.Window.q_mem
#print axioms Crossings.Geometry.Window.q_mono
#print axioms Crossings.Geometry.Window.p_q
#print axioms Crossings.Geometry.Window.q_strict
#print axioms Crossings.Geometry.Window.q_gain
#print axioms Crossings.Geometry.Window.after_q
#print axioms Crossings.Geometry.Window.low_q
#print axioms Crossings.Geometry.Window.last_lim
#print axioms Crossings.Geometry.Window.RobustDate
#print axioms Crossings.Geometry.Window.robust_iff
#print axioms Crossings.Geometry.Window.robust_order

-- Crossings.Geometry.Diffuse
#print axioms Crossings.Geometry.singleton_null_of_atomless
#print axioms Crossings.Geometry.supported_outside
#print axioms Crossings.Geometry.supported_pair
#print axioms Crossings.Geometry.atomless_of_singleton_null
#print axioms Crossings.Geometry.supported_probability
#print axioms Crossings.Geometry.Cell
#print axioms Crossings.Geometry.Cell.exists_of_positive
#print axioms Crossings.Geometry.Cell.nonempty
#print axioms Crossings.Geometry.Cell.Core
#print axioms Crossings.Geometry.Cell.exists_core
#print axioms Crossings.Geometry.Cell.part
#print axioms Crossings.Geometry.Cell.part_le
#print axioms Crossings.Geometry.Cell.part_diam
#print axioms Crossings.Geometry.Cell.split

-- Crossings.Geometry.Events
#print axioms Crossings.Geometry.IsFσ.measurable
#print axioms Crossings.Geometry.measurable_tuples
#print axioms Crossings.Geometry.cons_comp
#print axioms Crossings.Geometry.Pullback
#print axioms Crossings.Geometry.pullback_measurable
#print axioms Crossings.Geometry.ClassesNull
#print axioms Crossings.Geometry.ae_cons
#print axioms Crossings.Geometry.ae_event
#print axioms Crossings.Geometry.volume_event
#print axioms Crossings.Geometry.time_sample
#print axioms Crossings.Geometry.Window.Light
#print axioms Crossings.Geometry.Window.light_of_classes
#print axioms Crossings.Geometry.Window.light_cover
#print axioms Crossings.Geometry.Window.classes_null
#print axioms Crossings.Geometry.Window.diffuse_sample
#print axioms Crossings.Geometry.Window.level_sample

-- Crossings.Geometry.Families
#print axioms Crossings.Geometry.DisjointInteriors
#print axioms Crossings.Geometry.sort_family
#print axioms Crossings.Geometry.Packed.as_finset
#print axioms Crossings.Geometry.familySup
#print axioms Crossings.Geometry.Window.cap_eq_familySup

-- Crossings.Geometry.Finite
#print axioms Crossings.Geometry.log_two_pos
#print axioms Crossings.Geometry.log_three_pos
#print axioms Crossings.Geometry.log_rate
#print axioms Crossings.Geometry.log_rate_pos
#print axioms Crossings.Geometry.log_rate_le
#print axioms Crossings.Geometry.gamma_log_two
#print axioms Crossings.Geometry.ht_nonneg
#print axioms Crossings.Geometry.ht_eq_bits
#print axioms Crossings.Geometry.step_rates
#print axioms Crossings.Geometry.rates
#print axioms Crossings.Geometry.ht_dist
#print axioms Crossings.Geometry.last_le
#print axioms Crossings.Geometry.le_last
#print axioms Crossings.Geometry.last_mem
#print axioms Crossings.Geometry.last_mono
#print axioms Crossings.Geometry.even_le
#print axioms Crossings.Geometry.even_mono
#print axioms Crossings.Geometry.even_add
#print axioms Crossings.Geometry.even_step
#print axioms Crossings.Geometry.ht_min
#print axioms Crossings.Geometry.ht_min_le

-- Crossings.Geometry.Gain
#print axioms Crossings.Geometry.err
#print axioms Crossings.Geometry.err_step
#print axioms Crossings.Geometry.err_bound
#print axioms Crossings.Geometry.Window.err_lim
#print axioms Crossings.Geometry.Window.ones_lim
#print axioms Crossings.Geometry.Window.e_lim
#print axioms Crossings.Geometry.Window.e_add
#print axioms Crossings.Geometry.Window.e_self
#print axioms Crossings.Geometry.Window.e_nonneg
#print axioms Crossings.Geometry.Window.e_gap_lim
#print axioms Crossings.Geometry.Window.e_id
#print axioms Crossings.Geometry.Window.e_gain
#print axioms Crossings.Geometry.Window.e_speed

-- Crossings.Geometry.Glue
#print axioms Crossings.Geometry.Window.band_open
#print axioms Crossings.Geometry.Window.band_finite
#print axioms Crossings.Geometry.Window.interval_band
#print axioms Crossings.Geometry.Window.closed_band
#print axioms Crossings.Geometry.Window.q_measurable
#print axioms Crossings.Geometry.Window.q_image_measurable
#print axioms Crossings.Geometry.Window.q_image_subset
#print axioms Crossings.Geometry.Window.q_image_finite
#print axioms Crossings.Geometry.Window.jump_countable
#print axioms Crossings.Geometry.Window.removed_open
#print axioms Crossings.Geometry.Window.removed_subset
#print axioms Crossings.Geometry.Window.G_subset
#print axioms Crossings.Geometry.Window.G_disjoint
#print axioms Crossings.Geometry.Window.G_measurable
#print axioms Crossings.Geometry.Window.q_continuousOn
#print axioms Crossings.Geometry.Window.G_countable_loss
#print axioms Crossings.Geometry.Window.local_witness
#print axioms Crossings.Geometry.Window.glue
#print axioms Crossings.Geometry.Window.glue_segment

-- Crossings.Geometry.Intercept
#print axioms Crossings.Geometry.realIntercept
#print axioms Crossings.Geometry.realIntercept_nonneg
#print axioms Crossings.Geometry.err_exp
#print axioms Crossings.Geometry.intercept_le_err
#print axioms Crossings.Geometry.log_intercept_bound
#print axioms Crossings.Geometry.Window.log_size
#print axioms Crossings.Geometry.Window.intercept_tiny
#print axioms Crossings.Geometry.Window.intercept_bound

-- Crossings.Geometry.Limits
#print axioms Crossings.Geometry.ultra_bound
#print axioms Crossings.Geometry.ultra_sandwich
#print axioms Crossings.Geometry.Window.grow_pos
#print axioms Crossings.Geometry.Window.T_nonneg
#print axioms Crossings.Geometry.Window.lim_under
#print axioms Crossings.Geometry.Window.lim_mem
#print axioms Crossings.Geometry.Window.lim_mono
#print axioms Crossings.Geometry.Window.lim_lt
#print axioms Crossings.Geometry.Window.lim_add
#print axioms Crossings.Geometry.Window.lim_succ
#print axioms Crossings.Geometry.Window.lim_min
#print axioms Crossings.Geometry.Window.lim_max
#print axioms Crossings.Geometry.Window.date_le
#print axioms Crossings.Geometry.Window.floor_lim
#print axioms Crossings.Geometry.Window.date_lim_all
#print axioms Crossings.Geometry.Window.date_lim
#print axioms Crossings.Geometry.Window.lim_const
#print axioms Crossings.Geometry.Window.lim_sub
#print axioms Crossings.Geometry.Window.scale_lim
#print axioms Crossings.Geometry.Window.tendsto_pos_top

-- Crossings.Geometry.Maximal
#print axioms Crossings.Geometry.positive_split
#print axioms Crossings.Geometry.pair_obstruction
#print axioms Crossings.Geometry.AtomlessOn
#print axioms Crossings.Geometry.LebesgueOn
#print axioms Crossings.Geometry.Window.Dependent
#print axioms Crossings.Geometry.Window.pair_fails
#print axioms Crossings.Geometry.Window.Boxes
#print axioms Crossings.Geometry.Window.boxDomain
#print axioms Crossings.Geometry.Window.box_cover
#print axioms Crossings.Geometry.Window.maximal_atomless
#print axioms Crossings.Geometry.Window.maximal_volume

-- Crossings.Geometry.Packing
#print axioms Crossings.Geometry.weight_nil
#print axioms Crossings.Geometry.weight_cons
#print axioms Crossings.Geometry.weight_append
#print axioms Crossings.Geometry.len_nil
#print axioms Crossings.Geometry.len_cons
#print axioms Crossings.Geometry.len_append
#print axioms Crossings.Geometry.closedCovered
#print axioms Crossings.Geometry.covered_nil
#print axioms Crossings.Geometry.closedCovered_nil
#print axioms Crossings.Geometry.covered_cons
#print axioms Crossings.Geometry.closedCovered_cons
#print axioms Crossings.Geometry.closedCovered_append
#print axioms Crossings.Geometry.isOpen_covered
#print axioms Crossings.Geometry.isCompact_closedCovered
#print axioms Crossings.Geometry.closedCovered_countable
#print axioms Crossings.Geometry.covered_sub
#print axioms Crossings.Geometry.Packed.le
#print axioms Crossings.Geometry.Packed.left
#print axioms Crossings.Geometry.Packed.right
#print axioms Crossings.Geometry.Packed.mem
#print axioms Crossings.Geometry.Packed.mono
#print axioms Crossings.Geometry.Packed.append
#print axioms Crossings.Geometry.Packed.closedCovered_subset
#print axioms Crossings.Geometry.Packed.covered_subset
#print axioms Crossings.Geometry.Packed.weight_nonneg
#print axioms Crossings.Geometry.Packed.weight_le
#print axioms Crossings.Geometry.Packed.len_nonneg
#print axioms Crossings.Geometry.Packed.len_le
#print axioms Crossings.Geometry.packed_closed_null
#print axioms Crossings.Geometry.Packed.covered_eq_len
#print axioms Crossings.Geometry.Packed.closedCovered_eq_len
#print axioms Crossings.Geometry.mapped
#print axioms Crossings.Geometry.mapped_nil
#print axioms Crossings.Geometry.mapped_cons
#print axioms Crossings.Geometry.Packed.map
#print axioms Crossings.Geometry.closedCovered_image
#print axioms Crossings.Geometry.len_mapped

-- Crossings.Geometry.Profile
#print axioms Crossings.Geometry.ht_scaled_dist
#print axioms Crossings.Geometry.scaled_rates
#print axioms Crossings.Geometry.low_le
#print axioms Crossings.Geometry.le_low
#print axioms Crossings.Geometry.low_mono
#print axioms Crossings.Geometry.low_const
#print axioms Crossings.Geometry.low_mem
#print axioms Crossings.Geometry.Window.ht_lim
#print axioms Crossings.Geometry.Window.p_date
#print axioms Crossings.Geometry.Window.p_lim
#print axioms Crossings.Geometry.Window.p_nonneg
#print axioms Crossings.Geometry.Window.p_zero
#print axioms Crossings.Geometry.Window.p_end
#print axioms Crossings.Geometry.Window.p_slope
#print axioms Crossings.Geometry.Window.p_dist
#print axioms Crossings.Geometry.Window.p_cont
#print axioms Crossings.Geometry.Window.low_lim
#print axioms Crossings.Geometry.Window.h₀_nonneg
#print axioms Crossings.Geometry.Window.h₀_le
#print axioms Crossings.Geometry.Window.h₀_le_θ
#print axioms Crossings.Geometry.Window.band_pos
#print axioms Crossings.Geometry.Window.h₀_lim

-- Crossings.Geometry.Project
#print axioms Crossings.Geometry.AtomlessOn.project
#print axioms Crossings.Geometry.LebesgueOn.project
#print axioms Crossings.Geometry.AllDistinct.project
#print axioms Crossings.Geometry.Window.countable_extra
#print axioms Crossings.Geometry.Window.null_extra
#print axioms Crossings.Geometry.Window.LastCrossings.project
#print axioms Crossings.Geometry.Window.TimeCrossings.project

-- Crossings.Geometry.Refine
#print axioms Crossings.Geometry.core_event
#print axioms Crossings.Geometry.Tests
#print axioms Crossings.Geometry.Avoidable
#print axioms Crossings.Geometry.avoidable_tests
#print axioms Crossings.Geometry.Avoids
#print axioms Crossings.Geometry.Avoids.shrink
#print axioms Crossings.Geometry.refine_one
#print axioms Crossings.Geometry.finite_refine
#print axioms Crossings.Geometry.AvoidsThrough
#print axioms Crossings.Geometry.refine_all

-- Crossings.Geometry.Strict
#print axioms Crossings.Geometry.segment_indicator
#print axioms Crossings.Geometry.strict_indicator_gain
#print axioms Crossings.Geometry.Window.strict_gain

-- Crossings.Geometry.Time
#print axioms Crossings.Geometry.Window.rise_le
#print axioms Crossings.Geometry.Window.gaps_le
#print axioms Crossings.Geometry.Window.packed_len_bound
#print axioms Crossings.Geometry.Window.class_bound
#print axioms Crossings.Geometry.Window.times_bound
#print axioms Crossings.Geometry.Window.times_zero_min
#print axioms Crossings.Geometry.Window.times_measure

-- Crossings.Geometry.TimeClass
#print axioms Crossings.Geometry.timeClass
#print axioms Crossings.Geometry.discarded
#print axioms Crossings.Geometry.times
#print axioms Crossings.Geometry.TimeClasses
#print axioms Crossings.Geometry.TimeClasses.class_eq
#print axioms Crossings.Geometry.TimeClasses.class_rel
#print axioms Crossings.Geometry.TimeClasses.discarded_cover
#print axioms Crossings.Geometry.TimeClasses.discarded_measurable
#print axioms Crossings.Geometry.TimeClasses.times_measurable
#print axioms Crossings.Geometry.time_class_null
#print axioms Crossings.Geometry.time_cover_null
#print axioms Crossings.Geometry.times_subset

-- Crossings.Geometry.Tree
#print axioms Crossings.Geometry.Node
#print axioms Crossings.Geometry.initialNode
#print axioms Crossings.Geometry.eventually_separate
#print axioms Crossings.Geometry.Next
#print axioms Crossings.Geometry.next_exists
#print axioms Crossings.Geometry.Tree
#print axioms Crossings.Geometry.tree_exists
#print axioms Crossings.Geometry.Tree.scheme
#print axioms Crossings.Geometry.Tree.at_node
#print axioms Crossings.Geometry.Tree.antitone
#print axioms Crossings.Geometry.Tree.disjoint
#print axioms Crossings.Geometry.Tree.vanishing
#print axioms Crossings.Geometry.Tree.injective_map

-- Crossings.Geometry.Volume
#print axioms Crossings.Geometry.le_of_pos_loss
#print axioms Crossings.Geometry.Window.p_q_image
#print axioms Crossings.Geometry.Window.crossing_lipschitz
#print axioms Crossings.Geometry.Window.level_le_range
#print axioms Crossings.Geometry.Window.volume_split
#print axioms Crossings.Geometry.Window.range_split
#print axioms Crossings.Geometry.Window.exhaust
#print axioms Crossings.Geometry.Window.removed_mass
#print axioms Crossings.Geometry.Window.range_gain
#print axioms Crossings.Geometry.Window.speed_gain
#print axioms Crossings.Geometry.Window.level_gain_packed
#print axioms Crossings.Geometry.Window.weight_le_cap
#print axioms Crossings.Geometry.Window.cap_nonneg
#print axioms Crossings.Geometry.Window.e_le_cap
#print axioms Crossings.Geometry.Window.level_gain
#print axioms Crossings.Geometry.Window.basic_gain
#print axioms Crossings.Geometry.Window.equality_conditions

-- Crossings.Horizontal
#print axioms Crossings.countable_independent
#print axioms Crossings.horizontal_countable
#print axioms Crossings.horizontal_after_prefix

-- Crossings.Monomials
#print axioms Crossings.BasisBound
#print axioms Crossings.one_exchange
#print axioms Crossings.monomial_independence
#print axioms Crossings.monomial_minimum

-- Crossings.Motion
#print axioms Crossings.along
#print axioms Crossings.along_surjective
#print axioms Crossings.along_word
#print axioms Crossings.along_step
#print axioms Crossings.size_fraction
#print axioms Crossings.size_step
#print axioms Crossings.along_size
#print axioms Crossings.Tiny
#print axioms Crossings.tiny_move

-- Crossings.Normalization
#print axioms Crossings.ratHeight
#print axioms Crossings.cap_equiv
#print axioms Crossings.tiny_iff_height
#print axioms Crossings.shadow_iff_height
#print axioms Crossings.prescription_relative

-- Crossings.Observations
#print axioms Crossings.affine_independent
#print axioms Crossings.observations
#print axioms Crossings.ae_observations

-- Crossings.Orbit.Absorption
#print axioms Crossings.Arithmetic.Scale.integral_target
#print axioms Crossings.Arithmetic.Scale.absorb

-- Crossings.Orbit.Approx
#print axioms Crossings.Geometry.Window.early_positive
#print axioms Crossings.Geometry.Window.power_comparison

-- Crossings.Orbit.Charge
#print axioms Crossings.ClassExpansion.mask_small
#print axioms Crossings.ClassExpansion.mask_finite
#print axioms Crossings.ClassExpansion.same_rank
#print axioms Crossings.ClassExpansion.survivor_bound

-- Crossings.Orbit.Classes
#print axioms Crossings.Geometry.Window.expansion
#print axioms Crossings.Geometry.Window.class_countable
#print axioms Crossings.Geometry.Window.class_card
#print axioms Crossings.Geometry.Window.light

-- Crossings.Orbit.Corollaries
#print axioms Crossings.Geometry.Window.algClass_dates
#print axioms Crossings.Geometry.Window.algClass_origin
#print axioms Crossings.Geometry.Window.chart_all_dates
#print axioms Crossings.Geometry.Window.component_constant
#print axioms Crossings.Geometry.Window.slope_weight_increasing
#print axioms Crossings.Geometry.Window.outside_countable
#print axioms Crossings.Geometry.Window.ordered_family
#print axioms Crossings.Geometry.Window.packing_finset
#print axioms Crossings.Geometry.Window.rangeMeasure
#print axioms Crossings.Geometry.Window.combinedMeasure
#print axioms Crossings.Geometry.Window.rangeMeasure_apply
#print axioms Crossings.Geometry.Window.rangeMeasure_finite
#print axioms Crossings.Geometry.Window.rangeMeasure_atomless
#print axioms Crossings.Geometry.Window.combinedMeasure_apply
#print axioms Crossings.Geometry.Window.combinedMeasure_finite
#print axioms Crossings.Geometry.Window.combinedMeasure_atomless
#print axioms Crossings.Geometry.Window.combinedMeasure_real
#print axioms Crossings.Geometry.Window.combinedMeasure_bounds
#print axioms Crossings.Geometry.Window.component_mass
#print axioms Crossings.Geometry.Window.algClass_outside
#print axioms Crossings.Geometry.Window.algClass_time_null
#print axioms Crossings.Geometry.Window.exceptional_outside

-- Crossings.Orbit.CutWeights
#print axioms Crossings.Geometry.Window.cuts_adjacent
#print axioms Crossings.Geometry.Window.cuts_pos
#print axioms Crossings.Geometry.Window.cuts_inf
#print axioms Crossings.Geometry.Window.cuts_three
#print axioms Crossings.Geometry.Window.X_mono
#print axioms Crossings.Geometry.Window.X_three_mono
#print axioms Crossings.Geometry.Window.X_two_strict
#print axioms Crossings.Geometry.Window.cut_nonneg
#print axioms Crossings.Geometry.Window.difference_nonzero
#print axioms Crossings.Geometry.Window.diff_left
#print axioms Crossings.Geometry.Window.diff_right
#print axioms Crossings.Geometry.Window.small_integral
#print axioms Crossings.Geometry.Window.weighted_small
#print axioms Crossings.Geometry.Window.w_sum_bound

-- Crossings.Orbit.Decompose
#print axioms Crossings.Geometry.Window.decompose
#print axioms Crossings.Geometry.Window.Exchange
#print axioms Crossings.Geometry.Window.pack_adjusted
#print axioms Crossings.Geometry.Window.pack_bound
#print axioms Crossings.Geometry.Window.budget_of_exchange

-- Crossings.Orbit.Discount
#print axioms Crossings.Geometry.Window.oddMass
#print axioms Crossings.Geometry.Window.oddMass_nonneg
#print axioms Crossings.Geometry.Window.odd_cost
#print axioms Crossings.Geometry.Window.pack_prime_discount
#print axioms Crossings.Geometry.Window.odd_weight
#print axioms Crossings.Geometry.Window.discounted
#print axioms Crossings.Geometry.Window.discounted_zero
#print axioms Crossings.Geometry.Window.budget_adjusted
#print axioms Crossings.Geometry.Window.budget_odd

-- Crossings.Orbit.Displacement
#print axioms Crossings.Geometry.Window.R
#print axioms Crossings.Geometry.Window.D
#print axioms Crossings.Geometry.Window.BClass
#print axioms Crossings.Geometry.Window.Shadow
#print axioms Crossings.Geometry.Window.R_ne
#print axioms Crossings.Geometry.Window.R_unit
#print axioms Crossings.Geometry.Window.R_B
#print axioms Crossings.Geometry.Window.D_int
#print axioms Crossings.Geometry.Window.R_mul
#print axioms Crossings.Geometry.Window.D_mul
#print axioms Crossings.Geometry.Window.D_eq
#print axioms Crossings.Geometry.Window.R_val
#print axioms Crossings.Geometry.Window.D_val
#print axioms Crossings.Geometry.Window.R_height
#print axioms Crossings.Geometry.Window.D_height
#print axioms Crossings.Geometry.Window.same_time
#print axioms Crossings.Geometry.Window.small_B
#print axioms Crossings.Geometry.Window.same_B
#print axioms Crossings.Geometry.Window.X_two
#print axioms Crossings.Geometry.Window.BClass_iff
#print axioms Crossings.Geometry.Window.shadow_iff

-- Crossings.Orbit.Light
#print axioms Crossings.Geometry.Window.BandClass
#print axioms Crossings.Geometry.Window.BandClass.in_base
#print axioms Crossings.Geometry.Window.BandClass.support_iff
#print axioms Crossings.Geometry.Window.BandClass.data
#print axioms Crossings.Geometry.Window.BandClass.survives
#print axioms Crossings.Geometry.Window.BandClass.count
#print axioms Crossings.Geometry.Window.BandClass.card_between
#print axioms Crossings.Geometry.Window.light_of_expansion

-- Crossings.Orbit.Packing
#print axioms Crossings.Geometry.Window.exchange
#print axioms Crossings.Geometry.Window.packing
#print axioms Crossings.Geometry.Window.budget
#print axioms Crossings.Geometry.Window.prime_discount
#print axioms Crossings.Geometry.Window.odd_crossings
#print axioms Crossings.Geometry.Window.crossing_event
#print axioms Crossings.Geometry.Window.full_packing
#print axioms Crossings.Geometry.Window.shortmass
#print axioms Crossings.Geometry.Window.time_event

-- Crossings.Orbit.Piece
#print axioms Crossings.Geometry.Window.ordered_piece
#print axioms Crossings.Geometry.Window.piece
#print axioms Crossings.Geometry.Window.piece_product
#print axioms Crossings.Geometry.Window.piece_integral
#print axioms Crossings.Geometry.Window.piece_base
#print axioms Crossings.Geometry.Window.Saving
#print axioms Crossings.Geometry.Window.piece_estimate
#print axioms Crossings.Geometry.Window.Saving.add
#print axioms Crossings.Geometry.Window.Saving.neg
#print axioms Crossings.Geometry.Window.zero_saving
#print axioms Crossings.Geometry.Window.adjusted_start
#print axioms Crossings.Geometry.Window.terminal_weight
#print axioms Crossings.Geometry.Window.B_sum_piece

-- Crossings.Orbit.Power
#print axioms Crossings.Geometry.Window.pure_nat_pow
#print axioms Crossings.Geometry.Window.power
#print axioms Crossings.Geometry.Window.power_val
#print axioms Crossings.Geometry.Window.power_nat
#print axioms Crossings.Geometry.Window.power_pure
#print axioms Crossings.Geometry.Window.power_ne
#print axioms Crossings.Geometry.Window.power_inf
#print axioms Crossings.Geometry.Window.power_two
#print axioms Crossings.Geometry.Window.power_shift_val
#print axioms Crossings.Geometry.Window.power_shift_of_inf
#print axioms Crossings.Geometry.Window.near_power
#print axioms Crossings.Geometry.Window.bounded_power
#print axioms Crossings.Geometry.Window.power_min
#print axioms Crossings.Geometry.Window.power_budget

-- Crossings.Orbit.Setup
#print axioms Crossings.Geometry.Window.exists_iff
#print axioms Crossings.Geometry.Window.class_origin
#print axioms Crossings.Geometry.Window.same_word_change
#print axioms Crossings.Geometry.Window.RationalHit
#print axioms Crossings.Geometry.Window.shadow_affine
#print axioms Crossings.Geometry.Window.shadow_word
#print axioms Crossings.Geometry.Window.common_component
#print axioms Crossings.Geometry.Window.time_scaled

-- Crossings.Orbit.Shadow
#print axioms Crossings.Geometry.Window.Chart
#print axioms Crossings.Geometry.Window.chart_integral
#print axioms Crossings.Geometry.Window.chart_iff
#print axioms Crossings.Geometry.Window.between_chart
#print axioms Crossings.Geometry.Window.shadow_chart
#print axioms Crossings.Geometry.Window.chart_diff
#print axioms Crossings.Geometry.Window.chart_unique
#print axioms Crossings.Geometry.Window.common_chart
#print axioms Crossings.Geometry.Window.shadow_of_segment
#print axioms Crossings.Geometry.Window.shadow_class
#print axioms Crossings.Geometry.Window.link
#print axioms Crossings.Geometry.Window.chart_value
#print axioms Crossings.Geometry.Window.common

-- Crossings.Orbit.Shift
#print axioms Crossings.Finite.SignedShift
#print axioms Crossings.Finite.shiftHyp
#print axioms Crossings.Finite.boundedHyp
#print axioms Crossings.Geometry.Window.sign_small
#print axioms Crossings.Geometry.Window.shifted_term
#print axioms Crossings.Geometry.Window.signed_base
#print axioms Crossings.Finite.bits_power
#print axioms Crossings.Finite.shift_bits
#print axioms Crossings.Finite.bounded_bits
#print axioms Crossings.Finite.shift_example
#print axioms Crossings.Finite.shift_example_pos
#print axioms Crossings.Finite.bounded_example
#print axioms Crossings.Finite.discount_shift
#print axioms Crossings.Finite.discount_bounded

-- Crossings.Orbit.States
#print axioms Crossings.Arithmetic.two
#print axioms Crossings.Arithmetic.three
#print axioms Crossings.Arithmetic.v2
#print axioms Crossings.Arithmetic.v3
#print axioms Crossings.Arithmetic.corePrimes
#print axioms Crossings.Arithmetic.primes_ne
#print axioms Crossings.Arithmetic.Scale.w_nat
#print axioms Crossings.Arithmetic.Scale.w_inf_nat
#print axioms Crossings.Arithmetic.Scale.nat_integral
#print axioms Crossings.Arithmetic.Scale.e_nat_bound
#print axioms Crossings.Geometry.Window.scale
#print axioms Crossings.Geometry.Window.Within
#print axioms Crossings.Geometry.Window.at_date
#print axioms Crossings.Geometry.Window.at_I
#print axioms Crossings.Geometry.Window.state_mem
#print axioms Crossings.Geometry.Window.slope_mem
#print axioms Crossings.Geometry.Window.N
#print axioms Crossings.Geometry.Window.X
#print axioms Crossings.Geometry.Window.S
#print axioms Crossings.Geometry.Window.N_val
#print axioms Crossings.Geometry.Window.X_val
#print axioms Crossings.Geometry.Window.N0
#print axioms Crossings.Geometry.Window.S_val
#print axioms Crossings.Geometry.Window.N_ne
#print axioms Crossings.Geometry.Window.N_int
#print axioms Crossings.Geometry.Window.N_fin
#print axioms Crossings.Geometry.Window.N_h
#print axioms Crossings.Geometry.Window.N_inf
#print axioms Crossings.Geometry.Window.N_start
#print axioms Crossings.Geometry.Window.X_pure
#print axioms Crossings.Geometry.Window.X_ne
#print axioms Crossings.Geometry.Window.X_unit
#print axioms Crossings.Geometry.Window.X_B
#print axioms Crossings.Geometry.Window.S_int
#print axioms Crossings.Geometry.Window.X0
#print axioms Crossings.Geometry.Window.S0

-- Crossings.Orbit.Term
#print axioms Crossings.Geometry.Window.Expansion
#print axioms Crossings.Geometry.Window.slopeTag
#print axioms Crossings.Geometry.Window.Expansion.zero
#print axioms Crossings.Geometry.Window.Expansion.source_nonzero
#print axioms Crossings.Geometry.Window.Expansion.compare
#print axioms Crossings.Geometry.Window.Expansion.between
#print axioms Crossings.Geometry.Window.Expansion.two_slopes
#print axioms Crossings.Geometry.Window.Expansion.shadow

-- Crossings.Orbit.Word
#print axioms Crossings.Geometry.Window.R_word
#print axioms Crossings.Geometry.Window.D_word
#print axioms Crossings.Geometry.Window.R_two
#print axioms Crossings.Geometry.Window.R_three
#print axioms Crossings.Geometry.Window.R_inf
#print axioms Crossings.Geometry.Window.X_other
#print axioms Crossings.Geometry.Window.D_finite
#print axioms Crossings.Geometry.Window.D_three
#print axioms Crossings.Geometry.Window.D_inf
#print axioms Crossings.Geometry.Window.D_lambda
#print axioms Crossings.Geometry.Window.R_w

-- Crossings.Parameters.Affine
#print axioms Crossings.Geometry.Window.combine
#print axioms Crossings.Geometry.Window.affine
#print axioms Crossings.Geometry.Window.change_observations
#print axioms Crossings.Geometry.Window.small_coeff
#print axioms Crossings.Geometry.Window.change_all
#print axioms Crossings.Geometry.Window.Observe
#print axioms Crossings.Geometry.Window.Dates
#print axioms Crossings.Geometry.Window.observe
#print axioms Crossings.Geometry.Window.Simultaneous
#print axioms Crossings.Geometry.Window.simultaneous

-- Crossings.Parameters.Classes
#print axioms Crossings.Geometry.Window.cover_classes
#print axioms Crossings.Geometry.Window.exceptional_slopes
#print axioms Crossings.Geometry.Window.split_classes
#print axioms Crossings.Geometry.Window.exceptional_intercepts

-- Crossings.Parameters.Complex
#print axioms Crossings.Parameters.A
#print axioms Crossings.Parameters.inc
#print axioms Crossings.Parameters.inc_seq
#print axioms Crossings.Parameters.tiny
#print axioms Crossings.Parameters.wideC
#print axioms Crossings.Parameters.small_wide
#print axioms Crossings.Parameters.powers
#print axioms Crossings.Parameters.power_mem
#print axioms Crossings.Parameters.wideC_le
#print axioms Crossings.Parameters.enlarge
#print axioms Crossings.Parameters.base
#print axioms Crossings.Parameters.param
#print axioms Crossings.Parameters.enlarge_le
#print axioms Crossings.Parameters.enlarge_mono
#print axioms Crossings.Parameters.enlarge_empty
#print axioms Crossings.Parameters.vanishing
#print axioms Crossings.Parameters.tiny_stable
#print axioms Crossings.Parameters.power_stable
#print axioms Crossings.Parameters.core_stable
#print axioms Crossings.Parameters.Tame
#print axioms Crossings.Parameters.tame_of_generators
#print axioms Crossings.Parameters.tiny_tame
#print axioms Crossings.Parameters.wide_tame

-- Crossings.Parameters.Components
#print axioms Crossings.Parameters.rep_mem_iff
#print axioms Crossings.Parameters.component
#print axioms Crossings.Parameters.component_mem
#print axioms Crossings.Parameters.component_li
#print axioms Crossings.Parameters.mval
#print axioms Crossings.Parameters.seq_mval
#print axioms Crossings.Parameters.component_ai
#print axioms Crossings.Parameters.component_alg
#print axioms Crossings.Parameters.matrix_li
#print axioms Crossings.Parameters.ground
#print axioms Crossings.Parameters.extended
#print axioms Crossings.Parameters.ground_mono
#print axioms Crossings.Parameters.ground_le
#print axioms Crossings.Parameters.const_extended
#print axioms Crossings.Parameters.constants_clear
#print axioms Crossings.Parameters.extended_ai
#print axioms Crossings.Parameters.specialize

-- Crossings.Parameters.Controlled
#print axioms Crossings.Parameters.Controlled
#print axioms Crossings.Parameters.Controlled.mono
#print axioms Crossings.Parameters.Controlled.preserve
#print axioms Crossings.Parameters.fsigma_cover
#print axioms Crossings.Parameters.Controlled.fsigma
#print axioms Crossings.Parameters.finite_fibers
#print axioms Crossings.Parameters.Tight
#print axioms Crossings.Parameters.Tight.exceptional

-- Crossings.Parameters.Coordinates
#print axioms Crossings.Geometry.Window.embed
#print axioms Crossings.Geometry.Window.horizontal
#print axioms Crossings.Geometry.Window.vertical
#print axioms Crossings.Geometry.Window.algClass
#print axioms Crossings.Geometry.Window.embed_small
#print axioms Crossings.Geometry.Window.embed_base
#print axioms Crossings.Geometry.Window.horizontal_mem
#print axioms Crossings.Geometry.Window.horizontal_ne
#print axioms Crossings.Geometry.Window.embed_alg
#print axioms Crossings.Geometry.Window.algClass_iff
#print axioms Crossings.Geometry.Window.horizontal_ratio
#print axioms Crossings.Geometry.Window.D_tends
#print axioms Crossings.Geometry.Window.R_tends
#print axioms Crossings.Geometry.Window.horizontal_LF
#print axioms Crossings.Geometry.Window.vertical_LF
#print axioms Crossings.Geometry.Window.horizontal_controlled
#print axioms Crossings.Geometry.Window.vertical_controlled
#print axioms Crossings.Geometry.Window.shifted_controlled
#print axioms Crossings.Geometry.Window.horizontal_tight
#print axioms Crossings.Geometry.Window.vertical_tight

-- Crossings.Parameters.Diagonal
#print axioms Crossings.Parameters.choose_rows
#print axioms Crossings.Parameters.tests
#print axioms Crossings.Parameters.choices
#print axioms Crossings.Parameters.choose_event
#print axioms Crossings.Parameters.good_choices
#print axioms Crossings.Parameters.diag
#print axioms Crossings.Parameters.const
#print axioms Crossings.Parameters.diag_spec
#print axioms Crossings.Parameters.diag_seq
#print axioms Crossings.Parameters.diag_fixed
#print axioms Crossings.Parameters.diag_add
#print axioms Crossings.Parameters.diag_mul
#print axioms Crossings.Parameters.diag_neg
#print axioms Crossings.Parameters.diag_inv
#print axioms Crossings.Parameters.diag_zero
#print axioms Crossings.Parameters.diag_one
#print axioms Crossings.Parameters.diag_nz
#print axioms Crossings.Parameters.diag_sum
#print axioms Crossings.Parameters.LF
#print axioms Crossings.Parameters.mem_LF
#print axioms Crossings.Parameters.LF_mono
#print axioms Crossings.Parameters.LF_const
#print axioms Crossings.Parameters.diag_li
#print axioms Crossings.Parameters.diag_ai

-- Crossings.Parameters.Event
#print axioms Crossings.Geometry.Window.adjoin_alg
#print axioms Crossings.Geometry.Window.exceptional_step
#print axioms Crossings.Geometry.Window.smallField
#print axioms Crossings.Geometry.Window.coeffField
#print axioms Crossings.Geometry.Window.event
#print axioms Crossings.Geometry.Window.bad_fsigma
#print axioms Crossings.Geometry.Window.event_data

-- Crossings.Parameters.Fibers
#print axioms Crossings.Geometry.Window.B_equiv
#print axioms Crossings.Geometry.Window.alg_of_base
#print axioms Crossings.Geometry.Window.alg_meas
#print axioms Crossings.Geometry.Window.Fiber
#print axioms Crossings.Geometry.Window.diff
#print axioms Crossings.Geometry.Window.slopeUnit
#print axioms Crossings.Geometry.Window.diff_alg
#print axioms Crossings.Geometry.Window.slopeUnit_mem
#print axioms Crossings.Geometry.Window.diff_D
#print axioms Crossings.Geometry.Window.diff_int
#print axioms Crossings.Geometry.Window.diff_height
#print axioms Crossings.Geometry.Window.diff_w
#print axioms Crossings.Geometry.Window.diff_e
#print axioms Crossings.Geometry.Window.time_classes

-- Crossings.Parameters.Formats
#print axioms Crossings.Parameters.Stable
#print axioms Crossings.Parameters.Stable.of_singleton
#print axioms Crossings.Parameters.Stable.union
#print axioms Crossings.Parameters.Stable.unary
#print axioms Crossings.Parameters.Stable.binary
#print axioms Crossings.Parameters.Formats
#print axioms Crossings.Parameters.Formats.tower
#print axioms Crossings.Parameters.Formats.tower_mono
#print axioms Crossings.Parameters.Formats.tower_stable
#print axioms Crossings.Parameters.Formats.tower_cover
#print axioms Crossings.Parameters.Formats.generated
#print axioms Crossings.Parameters.Formats.Fails
#print axioms Crossings.Parameters.Formats.failures
#print axioms Crossings.Parameters.Formats.persists

-- Crossings.Parameters.Lists
#print axioms Crossings.Geometry.Window.lists
#print axioms Crossings.Geometry.Window.rational_small
#print axioms Crossings.Geometry.Window.choices
#print axioms Crossings.Geometry.Window.independent
#print axioms Crossings.Geometry.Window.one_position
#print axioms Crossings.Geometry.Window.samples

-- Crossings.Parities
#print axioms Crossings.step
#print axioms Crossings.word
#print axioms Crossings.word_iff
#print axioms Crossings.parity_bijection
#print axioms Crossings.noisy_crossing
#print axioms Crossings.periodic_lock

-- Crossings.Prescription
#print axioms Crossings.touches
#print axioms Crossings.schedule
#print axioms Crossings.inside
#print axioms Crossings.Alphabet.Small
#print axioms Crossings.empty_window
#print axioms Crossings.interior_cell
#print axioms Crossings.refined_cell
#print axioms Crossings.inside.mono
#print axioms Crossings.dense_obstruction
#print axioms Crossings.gap_obstruction
#print axioms Crossings.marked_window
#print axioms Crossings.prescribe

-- Crossings.PrescriptionBridge.Affine
#print axioms Crossings.PrescriptionBridge.duration_grow
#print axioms Crossings.PrescriptionBridge.Realized.window
#print axioms Crossings.PrescriptionBridge.levels
#print axioms Crossings.PrescriptionBridge.affine
#print axioms Crossings.PrescriptionBridge.endpoints
#print axioms Crossings.PrescriptionBridge.band_image
#print axioms Crossings.PrescriptionBridge.inverse
#print axioms Crossings.PrescriptionBridge.no_jumps

-- Crossings.PrescriptionBridge.Boundary
#print axioms Crossings.Geometry.Boundary.start
#print axioms Crossings.Geometry.Boundary.OddWindow
#print axioms Crossings.Geometry.Boundary.endpoint
#print axioms Crossings.Geometry.Boundary.exists_window
#print axioms Crossings.Geometry.Boundary.all_odd
#print axioms Crossings.Geometry.Boundary.relation
#print axioms Crossings.Geometry.Boundary.affine
#print axioms Crossings.Geometry.Boundary.pure_state
#print axioms Crossings.Geometry.Boundary.state_mem
#print axioms Crossings.Geometry.Boundary.dependent
#print axioms Crossings.Geometry.Boundary.no_time
#print axioms Crossings.Geometry.Boundary.no_cantor
#print axioms Crossings.Geometry.Boundary.no_time_result
#print axioms Crossings.Geometry.Boundary.profile
#print axioms Crossings.Geometry.Boundary.one_class
#print axioms Crossings.Geometry.Boundary.no_times
#print axioms Crossings.Geometry.Boundary.all_shadow
#print axioms Crossings.Geometry.Boundary.no_levels
#print axioms Crossings.Geometry.Boundary.zero_slack

-- Crossings.PrescriptionBridge.Construction
#print axioms Crossings.PrescriptionBridge.Realized.unique
#print axioms Crossings.PrescriptionBridge.Test
#print axioms Crossings.PrescriptionBridge.Realized.test_eq
#print axioms Crossings.PrescriptionBridge.Realized.block_test
#print axioms Crossings.PrescriptionBridge.Realized.block_test_iff
#print axioms Crossings.PrescriptionBridge.three_blocks
#print axioms Crossings.PrescriptionBridge.Initial.fraction
#print axioms Crossings.PrescriptionBridge.Exact.removed
#print axioms Crossings.PrescriptionBridge.nonprincipal_iff
#print axioms Crossings.PrescriptionBridge.construction

-- Crossings.PrescriptionBridge.Data
#print axioms Crossings.PrescriptionBridge.Orbit
#print axioms Crossings.PrescriptionBridge.Realized
#print axioms Crossings.PrescriptionBridge.Exact
#print axioms Crossings.PrescriptionBridge.initialClosed
#print axioms Crossings.PrescriptionBridge.Initial

-- Crossings.PrescriptionBridge.Initial
#print axioms Crossings.PrescriptionBridge.initial_closed
#print axioms Crossings.PrescriptionBridge.initial_eq
#print axioms Crossings.PrescriptionBridge.tail_blocks
#print axioms Crossings.PrescriptionBridge.initial_mass
#print axioms Crossings.PrescriptionBridge.initial_segment

-- Crossings.PrescriptionBridge.Main
#print axioms Crossings.PrescriptionBridge.slope
#print axioms Crossings.PrescriptionBridge.realize
#print axioms Crossings.PrescriptionBridge.Realized.survives
#print axioms Crossings.PrescriptionBridge.Realized.exact
#print axioms Crossings.PrescriptionBridge.relative_closure
#print axioms Crossings.PrescriptionBridge.prescription
#print axioms Crossings.PrescriptionBridge.theorem_6_4

-- Crossings.PrescriptionBridge.Shadow
#print axioms Crossings.PrescriptionBridge.date_eq
#print axioms Crossings.PrescriptionBridge.shadow_iff

-- Crossings.Profiles
#print axioms Crossings.bits
#print axioms Crossings.gamma
#print axioms Crossings.gamma_range
#print axioms Crossings.bit_error
#print axioms Crossings.linear_profile
#print axioms Crossings.integer_prescription
#print axioms Crossings.crossing_location
#print axioms Crossings.slope_requires_two

-- Crossings.Realization
#print axioms Crossings.Bits
#print axioms Crossings.ones
#print axioms Crossings.intercept
#print axioms Crossings.shortcut_step
#print axioms Crossings.tail_word
#print axioms Crossings.ones_succ
#print axioms Crossings.affine_word
#print axioms Crossings.height_sandwich
#print axioms Crossings.realize_bits
#print axioms Crossings.distinct_intercepts
#print axioms Crossings.hole
#print axioms Crossings.block
#print axioms Crossings.hole_le
#print axioms Crossings.block_ones
#print axioms Crossings.block_injective
#print axioms Crossings.alphabet
#print axioms Crossings.realize_schedule
#print axioms Crossings.split_ones
#print axioms Crossings.ones_le
#print axioms Crossings.aligned_ones
#print axioms Crossings.prefix_counts
#print axioms Crossings.uniform_profile
#print axioms Crossings.last_iff
#print axioms Crossings.crossing_odd

-- Crossings.Sampling
#print axioms Crossings.diffuse_tuples
#print axioms Crossings.ae_independent
#print axioms Crossings.ae_independent_of_classes

-- Crossings.Separation
#print axioms Crossings.term_between
#print axioms Crossings.ClassExpansion
#print axioms Crossings.ClassExpansion.ofPlaces
#print axioms Crossings.ClassExpansion.Survives
#print axioms Crossings.ClassExpansion.mask
#print axioms Crossings.ClassExpansion.mask_ne
#print axioms Crossings.ClassExpansion.finite_between
#print axioms Crossings.ClassExpansion.countable

-- Crossings.Sharp.Affine
#print axioms Crossings.Sharp.intercept
#print axioms Crossings.Sharp.intercept_val
#print axioms Crossings.Sharp.intercept_ne
#print axioms Crossings.Sharp.intercept_two
#print axioms Crossings.Sharp.phase
#print axioms Crossings.Sharp.middle_value
#print axioms Crossings.Sharp.open_band
#print axioms Crossings.Sharp.crossing_late
#print axioms Crossings.Sharp.no_survivors

-- Crossings.Sharp.Count
#print axioms Crossings.Sharp.Passes
#print axioms Crossings.Sharp.Passes.injective
#print axioms Crossings.Sharp.Passes.level_stable
#print axioms Crossings.Sharp.level_lower_of_passes
#print axioms Crossings.Sharp.inner_le_width
#print axioms Crossings.Sharp.inner_eq_width
#print axioms Crossings.Sharp.arity_of_inner_eq

-- Crossings.Sharp.Generic
#print axioms Crossings.Sharp.generic_weights

-- Crossings.Sharp.Limit
#print axioms Crossings.Sharp.periodicWindow
#print axioms Crossings.Sharp.outside_prime
#print axioms Crossings.Sharp.width_eq
#print axioms Crossings.Sharp.three_term_count
#print axioms Crossings.Sharp.three_term_counterexample
#print axioms Crossings.Sharp.Recovers
#print axioms Crossings.Sharp.necessary
#print axioms Crossings.Sharp.recovery_iff
#print axioms Crossings.Sharp.one_parameter_finite
#print axioms Crossings.Sharp.one_parameter_zero

-- Crossings.Sharp.PairForms
#print axioms Crossings.Sharp.Pair.forms
#print axioms Crossings.Sharp.Pair.linear
#print axioms Crossings.Sharp.Pair.eval_linear
#print axioms Crossings.Sharp.Pair.forms_ne
#print axioms Crossings.Sharp.Pair.zeros
#print axioms Crossings.Sharp.Pair.specialize

-- Crossings.Sharp.PairIsolation
#print axioms Crossings.Sharp.Pair.isolate

-- Crossings.Sharp.PairPass
#print axioms Crossings.Sharp.pair_pass

-- Crossings.Sharp.PairSparse
#print axioms Crossings.Sharp.Pair.sparse_ne_zero
#print axioms Crossings.Sharp.Pair.powers
#print axioms Crossings.Sharp.Pair.product_powers
#print axioms Crossings.Sharp.Pair.collect
#print axioms Crossings.Sharp.Pair.three_terms

-- Crossings.Sharp.Positive
#print axioms Crossings.Finite.intercept_add_two_pow_le
#print axioms Crossings.Finite.three_term_test
#print axioms Crossings.Finite.bad_of_short_gap
#print axioms Crossings.Finite.short_date_gap
#print axioms Crossings.Finite.Mode.arity_zero_three
#print axioms Crossings.Finite.Mode.arity_best_zero_three
#print axioms Crossings.Finite.Mode.arity_F_zero_three
#print axioms Crossings.Finite.Mode.reverse_arity_three
#print axioms Crossings.Finite.Mode.reverse_arity_limits_three

-- Crossings.Sharp.Sampling
#print axioms Crossings.Sharp.Typical
#print axioms Crossings.Sharp.typical_ae
#print axioms Crossings.Sharp.Typical.injective
#print axioms Crossings.Sharp.typical_pass

-- Crossings.Sharp.State
#print axioms Crossings.Sharp.three_ratios
#print axioms Crossings.Sharp.eval_of_common_scalar
#print axioms Crossings.Sharp.state_pass

-- Crossings.Sharp.StateAI
#print axioms Crossings.Sharp.li_of_weight
#print axioms Crossings.Sharp.weight_prod
#print axioms Crossings.Sharp.ai_of_weight

-- Crossings.Sharp.StateExpansion
#print axioms Crossings.Sharp.phase_mem
#print axioms Crossings.Sharp.phase_ne
#print axioms Crossings.Sharp.translated_remainder
#print axioms Crossings.Sharp.state_partner

-- Crossings.Sharp.StateLift
#print axioms Crossings.Sharp.pure_empty
#print axioms Crossings.Sharp.pure_product
#print axioms Crossings.Sharp.bad_lift

-- Crossings.Sharp.StateProjection
#print axioms Crossings.Sharp.offClass
#print axioms Crossings.Sharp.one_not_offClass
#print axioms Crossings.Sharp.offClass_mul
#print axioms Crossings.Sharp.offClass_zero
#print axioms Crossings.Sharp.positive_offClass

-- Crossings.Sharp.Weights
#print axioms Crossings.Sharp.middle_lim
#print axioms Crossings.Sharp.halfPower
#print axioms Crossings.Sharp.mainFactor
#print axioms Crossings.Sharp.moving
#print axioms Crossings.Sharp.main_val
#print axioms Crossings.Sharp.main_pure
#print axioms Crossings.Sharp.main_ne
#print axioms Crossings.Sharp.moving_ne
#print axioms Crossings.Sharp.moving_pure
#print axioms Crossings.Sharp.main_weight
#print axioms Crossings.Sharp.moving_two
#print axioms Crossings.Sharp.moving_prime

-- Crossings.Sharp.Word
#print axioms Crossings.Sharp.half
#print axioms Crossings.Sharp.spanN
#print axioms Crossings.Sharp.start
#print axioms Crossings.Sharp.lo
#print axioms Crossings.Sharp.hi
#print axioms Crossings.Sharp.left
#print axioms Crossings.Sharp.width
#print axioms Crossings.Sharp.right

-- Crossings.Sharp.WordEnds
#print axioms Crossings.Sharp.width_pos
#print axioms Crossings.Sharp.left_lt_right
#print axioms Crossings.Sharp.spanN_tendsto
#print axioms Crossings.Sharp.size_tendsto
#print axioms Crossings.Sharp.band_eventually
#print axioms Crossings.Sharp.start_bound
#print axioms Crossings.Sharp.initial_tendsto
#print axioms Crossings.Sharp.lo_tendsto
#print axioms Crossings.Sharp.hi_tendsto

-- Crossings.Sharp.WordSuffix
#print axioms Crossings.Sharp.base_gt
#print axioms Crossings.Sharp.start_pos
#print axioms Crossings.Sharp.midpoint
#print axioms Crossings.Sharp.phaseAbs
#print axioms Crossings.Sharp.suffix_formula
#print axioms Crossings.Sharp.endpoint
#print axioms Crossings.Sharp.suffix
#print axioms Crossings.Sharp.valid_band

-- Crossings.Slopes
#print axioms Crossings.powerValue
#print axioms Crossings.rationalExponents
#print axioms Crossings.SlopeData
#print axioms Crossings.SlopeData.on_independent_dates
#print axioms Crossings.SlopeData.exceptional

-- Crossings.Survivors
#print axioms Crossings.idx
#print axioms Crossings.cap
#print axioms Crossings.ratSize
#print axioms Crossings.Alphabet.Shadow
#print axioms Crossings.Alphabet.Survivors
#print axioms Crossings.cap_large
#print axioms Crossings.size_abs
#print axioms Crossings.gap_room
#print axioms Crossings.cap_fit
#print axioms Crossings.Alphabet.shadow_small
#print axioms Crossings.Alphabet.no_shadow
#print axioms Crossings.Alphabet.shadow_of_gap
#print axioms Crossings.Alphabet.survivor_exact
#print axioms Crossings.block_expansion
#print axioms Crossings.prescribed_windows

-- Crossings.Tail.AllOdd
#print axioms Crossings.Tail.all_odd_formula
#print axioms Crossings.Tail.all_odd_parity
#print axioms Crossings.Tail.all_odd_bits
#print axioms Crossings.Tail.all_odd_min
#print axioms Crossings.Tail.all_odd_end
#print axioms Crossings.Tail.all_odd_band
#print axioms Crossings.Tail.all_odd_obstruction
#print axioms Crossings.Tail.all_odd_count
#print axioms Crossings.Tail.all_odd_pos
#print axioms Crossings.Tail.all_odd_sharpness
#print axioms Crossings.Tail.shorter_run

-- Crossings.Tail.Example
#print axioms Crossings.Tail.three_phases
#print axioms Crossings.Tail.threeFormat
#print axioms Crossings.Tail.three_full
#print axioms Crossings.Tail.three_support
#print axioms Crossings.Tail.three_primes_minimal
#print axioms Crossings.Tail.three_limit

-- Crossings.Tail.Grid
#print axioms Crossings.Tail.low
#print axioms Crossings.Tail.high
#print axioms Crossings.Tail.fraction
#print axioms Crossings.Tail.levels_error
#print axioms Crossings.Tail.low_error
#print axioms Crossings.Tail.grid_error
#print axioms Crossings.Tail.full_grid
#print axioms Crossings.Tail.eventually_band
#print axioms Crossings.Tail.full_limit
#print axioms Crossings.Tail.tail_grid
#print axioms Crossings.Tail.upper_count
#print axioms Crossings.Tail.tail_grid_in_band
#print axioms Crossings.Tail.eventually_upper
#print axioms Crossings.Tail.full_grow
#print axioms Crossings.Tail.fraction_of_rate

-- Crossings.Tail.Limit
#print axioms Crossings.Tail.unit_list
#print axioms Crossings.Tail.one_shared
#print axioms Crossings.Tail.inner_lower
#print axioms Crossings.Tail.ultra_lower
#print axioms Crossings.Tail.rate_limit
#print axioms Crossings.Tail.available_offsets
#print axioms Crossings.Tail.fraction_limit
#print axioms Crossings.Tail.initial_segment_limit
#print axioms Crossings.Tail.full_at_one
#print axioms Crossings.Tail.periodic_at_zero
#print axioms Crossings.Tail.zero_count
#print axioms Crossings.Tail.empty_at_zero

-- Crossings.Tail.Periodic
#print axioms Crossings.Tail.fixed
#print axioms Crossings.Tail.phase
#print axioms Crossings.Tail.parameter
#print axioms Crossings.Tail.start
#print axioms Crossings.Tail.fixed_eq
#print axioms Crossings.Tail.Periodic
#print axioms Crossings.Tail.Periodic.aligned
#print axioms Crossings.Tail.Periodic.along_phase
#print axioms Crossings.Tail.Periodic.obstruct
#print axioms Crossings.Tail.PhaseSupport
#print axioms Crossings.Tail.offsets_of_height
#print axioms Crossings.Tail.PhaseSupport.offsets

-- Crossings.Tail.Signed
#print axioms Crossings.Tail.Power
#print axioms Crossings.Tail.power_one
#print axioms Crossings.Tail.prime_ne
#print axioms Crossings.Tail.Power.mul
#print axioms Crossings.Tail.Power.div
#print axioms Crossings.Tail.power_prime
#print axioms Crossings.Tail.power_nat
#print axioms Crossings.Tail.Supported
#print axioms Crossings.Tail.Offset
#print axioms Crossings.Tail.offset_height
#print axioms Crossings.Tail.Supported.offset
#print axioms Crossings.Tail.linear
#print axioms Crossings.Tail.bad
#print axioms Crossings.Tail.Obstruction
#print axioms Crossings.Tail.exactCount_cut

-- Crossings.Traces
#print axioms Crossings.TraceData
#print axioms Crossings.TraceData.uniform_order
#print axioms Crossings.TraceData.exponents
#print axioms Crossings.TraceData.trace_space
#print axioms Crossings.TraceData.recover

-- Crossings.Transfer
#print axioms Crossings.diagonal
#print axioms Crossings.uniform_ball
#print axioms Crossings.compact_transfer
#print axioms Crossings.uniform_transfer
