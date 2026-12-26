module

import Records

/-! Types and axiom dependencies in paper order. Names shared by
several arguments are repeated under the corresponding statements. -/

-- 1.1  thm:integer  Translated integer law
#check Collatz.B2.records
#print axioms Collatz.B2.records
#check Collatz.B2.IntegerStatement
#print axioms Collatz.B2.IntegerStatement
#check Collatz.B2.Starts.Request
#print axioms Collatz.B2.Starts.Request
#check Collatz.B2.Starts.Request.Valid
#print axioms Collatz.B2.Starts.Request.Valid
#check Collatz.B2.Starts.Request.need
#print axioms Collatz.B2.Starts.Request.need
#check Collatz.B2.Starts.Request.price
#print axioms Collatz.B2.Starts.Request.price
#check Collatz.B2.Starts.mem_sample
#print axioms Collatz.B2.Starts.mem_sample
#check Collatz.B2.Starts.integer_law
#print axioms Collatz.B2.Starts.integer_law
#check Collatz.B2.Starts.Law
#print axioms Collatz.B2.Starts.Law
#check Collatz.B2.Starts.Law.conditional
#print axioms Collatz.B2.Starts.Law.conditional
#check Collatz.B2.Starts.short_law
#print axioms Collatz.B2.Starts.short_law
#check Collatz.B2.Starts.Law.relative
#print axioms Collatz.B2.Starts.Law.relative
#check Collatz.B2.Starts.cylinder_discrepancy
#print axioms Collatz.B2.Starts.cylinder_discrepancy
#check Collatz.B2.Starts.natural_density
#print axioms Collatz.B2.Starts.natural_density
#check Collatz.B2.Starts.cylinder_limit
#print axioms Collatz.B2.Starts.cylinder_limit
#check Collatz.B2.Starts.mainTerm
#print axioms Collatz.B2.Starts.mainTerm
#check Collatz.B2.Starts.mainTerm_eq
#print axioms Collatz.B2.Starts.mainTerm_eq
#check Collatz.B2.Starts.err_article
#print axioms Collatz.B2.Starts.err_article
#check Collatz.B2.Starts.Law.full_string
#print axioms Collatz.B2.Starts.Law.full_string
#check Collatz.B2.Starts.translated
#print axioms Collatz.B2.Starts.translated

-- 1.2  thm:band  Record mass
#check Collatz.B2.MassStatement
#print axioms Collatz.B2.MassStatement
#check Collatz.B2.Band.slots
#print axioms Collatz.B2.Band.slots
#check Collatz.B2.Band.mass
#print axioms Collatz.B2.Band.mass
#check Collatz.B2.Band.density
#print axioms Collatz.B2.Band.density
#check Collatz.B2.Band.Bounds
#print axioms Collatz.B2.Band.Bounds
#check Collatz.B2.Band.band_mass
#print axioms Collatz.B2.Band.band_mass
#check Collatz.B2.Band.critical_lower
#print axioms Collatz.B2.Band.critical_lower
#check Collatz.B2.entropy_identity
#print axioms Collatz.B2.entropy_identity
#check Collatz.B2.Energy.theta_lt
#print axioms Collatz.B2.Energy.theta_lt
#check Collatz.B2.Energy.lambda_lt
#print axioms Collatz.B2.Energy.lambda_lt
#check Collatz.B2.Energy.densityScale_eq
#print axioms Collatz.B2.Energy.densityScale_eq

-- 1.3  thm:reserve  Stability of the first and last bits
#check Collatz.B2.ReserveStatement
#print axioms Collatz.B2.ReserveStatement
#check Collatz.B2.Band.observed_Aplus
#print axioms Collatz.B2.Band.observed_Aplus
#check Collatz.B2.Band.Event
#print axioms Collatz.B2.Band.Event
#check Collatz.B2.Band.readEnds
#print axioms Collatz.B2.Band.readEnds
#check Collatz.B2.Band.band_digits
#print axioms Collatz.B2.Band.band_digits
#check Collatz.B2.Band.Matched
#print axioms Collatz.B2.Band.Matched
#check Collatz.B2.Band.Matched.cell
#print axioms Collatz.B2.Band.Matched.cell
#check Collatz.B2.Band.Matched.total
#print axioms Collatz.B2.Band.Matched.total
#check Collatz.B2.Band.Matched.variation
#print axioms Collatz.B2.Band.Matched.variation

-- 1.4  thm:orbits  Remaining lifetime and descent
#check Collatz.B2.IntegerStatement
#print axioms Collatz.B2.IntegerStatement
#check Collatz.B2.Starts.Outcomes
#print axioms Collatz.B2.Starts.Outcomes
#check Collatz.B2.Starts.actual_orbits
#print axioms Collatz.B2.Starts.actual_orbits
#check Collatz.B2.Starts.remain
#print axioms Collatz.B2.Starts.remain
#check Collatz.B2.Starts.later_eq
#print axioms Collatz.B2.Starts.later_eq
#check Collatz.B2.Starts.Law.lifespan
#print axioms Collatz.B2.Starts.Law.lifespan
#check Collatz.B2.Starts.lifeRate_pos
#print axioms Collatz.B2.Starts.lifeRate_pos
#check Collatz.B2.Starts.Outcomes.lifetime
#print axioms Collatz.B2.Starts.Outcomes.lifetime
#check Collatz.B2.Starts.failures
#print axioms Collatz.B2.Starts.failures
#check Collatz.B2.Starts.completion_tail
#print axioms Collatz.B2.Starts.completion_tail
#check Collatz.B2.Starts.Law.fast_partial
#print axioms Collatz.B2.Starts.Law.fast_partial
#check Collatz.B2.Starts.Law.drop_partial
#print axioms Collatz.B2.Starts.Law.drop_partial
#check Collatz.B2.Starts.bitRate_pos
#print axioms Collatz.B2.Starts.bitRate_pos
#check Collatz.B2.Starts.Law.descent_bits
#print axioms Collatz.B2.Starts.Law.descent_bits
#check Collatz.B2.Starts.Law.descent
#print axioms Collatz.B2.Starts.Law.descent
#check Collatz.B2.Starts.translated
#print axioms Collatz.B2.Starts.translated

-- 2.1  lem:code  Realizations and endpoints
#check Collatz.B2.realize
#print axioms Collatz.B2.realize
#check Collatz.B2.num_bits
#print axioms Collatz.B2.num_bits
#check Collatz.B2.num_append
#print axioms Collatz.B2.num_append
#check Collatz.B2.num_injective
#print axioms Collatz.B2.num_injective
#check Collatz.B2.Path.encode
#print axioms Collatz.B2.Path.encode
#check Collatz.B2.schedule_path
#print axioms Collatz.B2.schedule_path
#check Collatz.B2.Gaps.word_class
#print axioms Collatz.B2.Gaps.word_class
#check Collatz.B2.Gaps.starts_iff
#print axioms Collatz.B2.Gaps.starts_iff
#check Collatz.B2.Gaps.ends_iff
#print axioms Collatz.B2.Gaps.ends_iff
#check Collatz.B2.Gaps.paired
#print axioms Collatz.B2.Gaps.paired
#check Collatz.B2.Gaps.normalized_sum
#print axioms Collatz.B2.Gaps.normalized_sum
#check Collatz.B2.Gaps.intercept_formula
#print axioms Collatz.B2.Gaps.intercept_formula
#check Collatz.B2.Gaps.entry
#print axioms Collatz.B2.Gaps.entry
#check Collatz.B2.Gaps.list_spec
#print axioms Collatz.B2.Gaps.list_spec
#check Collatz.B2.Gaps.list_pair
#print axioms Collatz.B2.Gaps.list_pair
#check Collatz.B2.Gaps.same_list
#print axioms Collatz.B2.Gaps.same_list
#check Collatz.B2.Path.retarget
#print axioms Collatz.B2.Path.retarget

-- 2.2  lem:bell  The finite recursion
#check Collatz.B2.Path
#print axioms Collatz.B2.Path
#check Collatz.B2.table
#print axioms Collatz.B2.table
#check Collatz.B2.legal_step
#print axioms Collatz.B2.legal_step
#check Collatz.B2.short_step
#print axioms Collatz.B2.short_step
#check Collatz.B2.Path.intercept
#print axioms Collatz.B2.Path.intercept
#check Collatz.B2.table_floor
#print axioms Collatz.B2.table_floor
#check Collatz.B2.table_attains
#print axioms Collatz.B2.table_attains
#check Collatz.B2.big_gap
#print axioms Collatz.B2.big_gap
#check Collatz.B2.Path.le_table
#print axioms Collatz.B2.Path.le_table
#check Collatz.B2.table_period
#print axioms Collatz.B2.table_period
#check Collatz.B2.Energy.accumulated_eq
#print axioms Collatz.B2.Energy.accumulated_eq
#check Collatz.B2.Energy.best
#print axioms Collatz.B2.Energy.best

-- 2.3  def:record  Intercept record
#check Collatz.B2.Record
#print axioms Collatz.B2.Record
#check Collatz.B2.Veto
#print axioms Collatz.B2.Veto
#check Collatz.B2.Wins
#print axioms Collatz.B2.Wins
#check Collatz.B2.record_iff
#print axioms Collatz.B2.record_iff
#check Collatz.B2.SameGaps.table_eq
#print axioms Collatz.B2.SameGaps.table_eq
#check Collatz.B2.actual
#print axioms Collatz.B2.actual
#check Collatz.B2.Starts.retained
#print axioms Collatz.B2.Starts.retained
#check Collatz.B2.Energy.margin
#print axioms Collatz.B2.Energy.margin
#check Collatz.B2.Energy.threshold
#print axioms Collatz.B2.Energy.threshold
#check Collatz.B2.Gaps.retained_list
#print axioms Collatz.B2.Gaps.retained_list
#check Collatz.B2.Gaps.lists
#print axioms Collatz.B2.Gaps.lists
#check Collatz.B2.Gaps.mem_lists
#print axioms Collatz.B2.Gaps.mem_lists
#check Collatz.B2.Gaps.count_lists
#print axioms Collatz.B2.Gaps.count_lists
#check Collatz.B2.Gaps.list_number
#print axioms Collatz.B2.Gaps.list_number
#check Collatz.B2.Gaps.margin_same
#print axioms Collatz.B2.Gaps.margin_same

-- 2.4  lem:prefix  Uniqueness and inheritance
#check Collatz.B2.Path.unique
#print axioms Collatz.B2.Path.unique
#check Collatz.B2.Wins.prefix
#print axioms Collatz.B2.Wins.prefix
#check Collatz.B2.Starts.retained_prefix
#print axioms Collatz.B2.Starts.retained_prefix
#check Collatz.B2.record_floor
#print axioms Collatz.B2.record_floor
#check Collatz.B2.margin_le
#print axioms Collatz.B2.margin_le
#check Collatz.B2.Energy.margin_le_third
#print axioms Collatz.B2.Energy.margin_le_third
#check Collatz.B2.Energy.margin_prefix
#print axioms Collatz.B2.Energy.margin_prefix
#check Collatz.B2.actual_live
#print axioms Collatz.B2.actual_live

-- 2.5  ex:equal  A loss at equal depth
#check Collatz.B2.Examples.equal_depth
#print axioms Collatz.B2.Examples.equal_depth
#check Collatz.B2.Examples.record_only
#print axioms Collatz.B2.Examples.record_only
#check Collatz.B2.Examples.gain_only
#print axioms Collatz.B2.Examples.gain_only
#check Collatz.B2.Examples.exact_path
#print axioms Collatz.B2.Examples.exact_path
#check Collatz.B2.Examples.path_bound
#print axioms Collatz.B2.Examples.path_bound
#check Collatz.B2.Examples.FirstGain
#print axioms Collatz.B2.Examples.FirstGain
#check Collatz.B2.Examples.FirstGain.before
#print axioms Collatz.B2.Examples.FirstGain.before
#check Collatz.B2.Examples.FirstGain.change
#print axioms Collatz.B2.Examples.FirstGain.change
#check Collatz.B2.Examples.FirstGain.inherit
#print axioms Collatz.B2.Examples.FirstGain.inherit
#check Collatz.B2.Examples.record_prefixes
#print axioms Collatz.B2.Examples.record_prefixes
#check Collatz.B2.Examples.gain_prefixes
#print axioms Collatz.B2.Examples.gain_prefixes
#check Collatz.B2.Examples.large_endpoint
#print axioms Collatz.B2.Examples.large_endpoint
#check Collatz.B2.Examples.uniform_order
#print axioms Collatz.B2.Examples.uniform_order
#check Collatz.B2.Examples.H10_461551
#print axioms Collatz.B2.Examples.H10_461551
#check Collatz.B2.Examples.H11_461551
#print axioms Collatz.B2.Examples.H11_461551
#check Collatz.B2.Examples.H11_692327
#print axioms Collatz.B2.Examples.H11_692327
#check Collatz.B2.Examples.H12_692327
#print axioms Collatz.B2.Examples.H12_692327
#check Collatz.B2.Examples.H6_581
#print axioms Collatz.B2.Examples.H6_581
#check Collatz.B2.Examples.H7_581
#print axioms Collatz.B2.Examples.H7_581
#check Collatz.B2.Examples.H9_92495
#print axioms Collatz.B2.Examples.H9_92495

-- 3.1  lem:plain  Local ballot estimates
#check Collatz.B2.bridge_bounds
#print axioms Collatz.B2.bridge_bounds
#check Collatz.B2.unit_cost
#print axioms Collatz.B2.unit_cost
#check Collatz.B2.Gaps.bit_ballot
#print axioms Collatz.B2.Gaps.bit_ballot
#check Collatz.B2.Gaps.prob_slices
#print axioms Collatz.B2.Gaps.prob_slices
#check Collatz.B2.Gaps.geometric_ballot
#print axioms Collatz.B2.Gaps.geometric_ballot
#check Collatz.B2.Gaps.sample_eq
#print axioms Collatz.B2.Gaps.sample_eq

-- 3.2  lem:visit  Intercept at a first crossing
#check Collatz.B2.drop_cost
#print axioms Collatz.B2.drop_cost
#check Collatz.B2.convolution
#print axioms Collatz.B2.convolution
#check Collatz.B2.flow_expansion
#print axioms Collatz.B2.flow_expansion
#check Collatz.B2.visit_bound
#print axioms Collatz.B2.visit_bound
#check Collatz.B2.first_moment
#print axioms Collatz.B2.first_moment

-- 3.3  lem:contraction  Contraction at a crossing
#check Collatz.B2.choose_reset
#print axioms Collatz.B2.choose_reset
#check Collatz.B2.toll_sum
#print axioms Collatz.B2.toll_sum
#check Collatz.B2.contract
#print axioms Collatz.B2.contract
#check Collatz.B2.toll_decay
#print axioms Collatz.B2.toll_decay

-- 3.4  lem:renewal  A shifted convolution bound
#check Collatz.B2.choose_ratio
#print axioms Collatz.B2.choose_ratio
#check Collatz.B2.right_choice
#print axioms Collatz.B2.right_choice
#check Collatz.B2.decay_ratio
#print axioms Collatz.B2.decay_ratio
#check Collatz.B2.tail_decay
#print axioms Collatz.B2.tail_decay
#check Collatz.B2.shift_weight
#print axioms Collatz.B2.shift_weight
#check Collatz.B2.shifted_convolution
#print axioms Collatz.B2.shifted_convolution
#check Collatz.B2.gauge_exists
#print axioms Collatz.B2.gauge_exists

-- 3.5  lem:weak  Weak survival
#check Collatz.B2.gauge_exists
#print axioms Collatz.B2.gauge_exists
#check Collatz.B2.Gauge.survival
#print axioms Collatz.B2.Gauge.survival
#check Collatz.B2.weak_endpoint
#print axioms Collatz.B2.weak_endpoint
#check Collatz.B2.weak_window
#print axioms Collatz.B2.weak_window
#check Collatz.B2.weak_survival
#print axioms Collatz.B2.weak_survival
#check Collatz.B2.Gauge.endpoint
#print axioms Collatz.B2.Gauge.endpoint
#check Collatz.B2.Gauge.window
#print axioms Collatz.B2.Gauge.window
#check Collatz.B2.Gauge.walk_window
#print axioms Collatz.B2.Gauge.walk_window
#check Collatz.B2.Gaps.common_survival
#print axioms Collatz.B2.Gaps.common_survival

-- 3.6  cor:deep  A minimum before the horizon
#check Collatz.B2.Gauge.free_bound
#print axioms Collatz.B2.Gauge.free_bound
#check Collatz.B2.deep_tail
#print axioms Collatz.B2.deep_tail
#check Collatz.B2.deep_survival
#print axioms Collatz.B2.deep_survival
#check Collatz.B2.Gauge.deep_bound
#print axioms Collatz.B2.Gauge.deep_bound
#check Collatz.B2.Gaps.common_survival
#print axioms Collatz.B2.Gaps.common_survival

-- 3.7  cor:weak-gap  Geometric gaps
#check Collatz.B2.Gaps.gapWeak
#print axioms Collatz.B2.Gaps.gapWeak
#check Collatz.B2.Gaps.live_gap
#print axioms Collatz.B2.Gaps.live_gap
#check Collatz.B2.Gaps.read_live
#print axioms Collatz.B2.Gaps.read_live
#check Collatz.B2.Gaps.geometric_survival
#print axioms Collatz.B2.Gaps.geometric_survival
#check Collatz.B2.Gaps.geometric_records
#print axioms Collatz.B2.Gaps.geometric_records
#check Collatz.B2.Gaps.gap_bound
#print axioms Collatz.B2.Gaps.gap_bound
#check Collatz.B2.Gaps.common_survival
#print axioms Collatz.B2.Gaps.common_survival

-- 4.1  lem:visits  Discounted visits
#check Collatz.B2.Band.one_bin
#print axioms Collatz.B2.Band.one_bin
#check Collatz.B2.Band.bridge_visit
#print axioms Collatz.B2.Band.bridge_visit
#check Collatz.B2.Band.central_sum
#print axioms Collatz.B2.Band.central_sum
#check Collatz.B2.Band.pot_cost
#print axioms Collatz.B2.Band.pot_cost
#check Collatz.B2.Band.flow_bound
#print axioms Collatz.B2.Band.flow_bound

-- 4.2  lem:band-rival  Cost of a rival at one cut
#check Collatz.B2.Band.rival
#print axioms Collatz.B2.Band.rival
#check Collatz.B2.Band.shift_length
#print axioms Collatz.B2.Band.shift_length
#check Collatz.B2.Band.shift_range
#print axioms Collatz.B2.Band.shift_range
#check Collatz.B2.Band.shift_floor
#print axioms Collatz.B2.Band.shift_floor
#check Collatz.B2.Band.shift_displacement
#print axioms Collatz.B2.Band.shift_displacement
#check Collatz.B2.Band.rival_image
#print axioms Collatz.B2.Band.rival_image
#check Collatz.B2.Band.rival_mass
#print axioms Collatz.B2.Band.rival_mass
#check Collatz.B2.Band.threat_mass
#print axioms Collatz.B2.Band.threat_mass
#check Collatz.B2.Band.threats_mass
#print axioms Collatz.B2.Band.threats_mass

-- 4.3  lem:band-gap  Separation of the two tables
#check Collatz.B2.Band.pinned_lower
#print axioms Collatz.B2.Band.pinned_lower
#check Collatz.B2.Band.budgets_exist
#print axioms Collatz.B2.Band.budgets_exist
#check Collatz.B2.Band.clean_mass
#print axioms Collatz.B2.Band.clean_mass
#check Collatz.B2.Band.path_budget
#print axioms Collatz.B2.Band.path_budget
#check Collatz.B2.Band.table_budget
#print axioms Collatz.B2.Band.table_budget
#check Collatz.B2.Band.jump
#print axioms Collatz.B2.Band.jump
#check Collatz.B2.Band.take_prefix
#print axioms Collatz.B2.Band.take_prefix
#check Collatz.B2.Band.clean_code
#print axioms Collatz.B2.Band.clean_code
#check Collatz.B2.Band.represented_cost
#print axioms Collatz.B2.Band.represented_cost
#check Collatz.B2.Band.tail_exists
#print axioms Collatz.B2.Band.tail_exists
#check Collatz.B2.Band.pick
#print axioms Collatz.B2.Band.pick
#check Collatz.B2.Band.critical_lower
#print axioms Collatz.B2.Band.critical_lower

-- 5.1  lem:group  The group law
#check Collatz.B2.Groups.agree
#print axioms Collatz.B2.Groups.agree
#check Collatz.B2.Groups.groupMass
#print axioms Collatz.B2.Groups.groupMass
#check Collatz.B2.Groups.conditionalWord
#print axioms Collatz.B2.Groups.conditionalWord
#check Collatz.B2.Groups.group_factor
#print axioms Collatz.B2.Groups.group_factor
#check Collatz.B2.Groups.group_probability
#print axioms Collatz.B2.Groups.group_probability
#check Collatz.B2.Groups.group_positive
#print axioms Collatz.B2.Groups.group_positive
#check Collatz.B2.Groups.slice_mean
#print axioms Collatz.B2.Groups.slice_mean
#check Collatz.B2.off_center
#print axioms Collatz.B2.off_center
#check Collatz.B2.Layout.irregular
#print axioms Collatz.B2.Layout.irregular

-- 5.2  lem:coordinates  Rotation at a cut
#check Collatz.B2.num_append
#print axioms Collatz.B2.num_append
#check Collatz.B2.peel_identity
#print axioms Collatz.B2.peel_identity
#check Collatz.B2.before_tail
#print axioms Collatz.B2.before_tail
#check Collatz.B2.checks_append
#print axioms Collatz.B2.checks_append
#check Collatz.B2.checks_old
#print axioms Collatz.B2.checks_old
#check Collatz.B2.slice_law
#print axioms Collatz.B2.slice_law

-- 5.3  lem:ordered  Joint estimate in a group
#check Collatz.B2.choose_fibres
#print axioms Collatz.B2.choose_fibres
#check Collatz.B2.Groups.signed_slice
#print axioms Collatz.B2.Groups.signed_slice
#check Collatz.B2.Groups.visible
#print axioms Collatz.B2.Groups.visible
#check Collatz.B2.Groups.controlled
#print axioms Collatz.B2.Groups.controlled
#check Collatz.B2.Groups.cost
#print axioms Collatz.B2.Groups.cost
#check Collatz.B2.Groups.signed_group
#print axioms Collatz.B2.Groups.signed_group
#check Collatz.B2.Groups.conditional_groups
#print axioms Collatz.B2.Groups.conditional_groups
#check Collatz.B2.free_at_large
#print axioms Collatz.B2.free_at_large

-- 5.4  thm:groups  A common matching for all selections
#check Collatz.B2.Layout.same
#print axioms Collatz.B2.Layout.same
#check Collatz.B2.Layout.Accepts
#print axioms Collatz.B2.Layout.Accepts
#check Collatz.B2.Layout.Room
#print axioms Collatz.B2.Layout.Room
#check Collatz.B2.Layout.law
#print axioms Collatz.B2.Layout.law
#check Collatz.B2.grouped_linear
#print axioms Collatz.B2.grouped_linear
#check Collatz.B2.Layout.irregular_charge
#print axioms Collatz.B2.Layout.irregular_charge
#check Collatz.B2.orbit_linear
#print axioms Collatz.B2.orbit_linear
#check Collatz.B2.critical_linear
#print axioms Collatz.B2.critical_linear

-- 5.5  lem:thin  A thin interval at a table value
#check Collatz.B2.normalized_append
#print axioms Collatz.B2.normalized_append
#check Collatz.B2.suffix_table
#print axioms Collatz.B2.suffix_table
#check Collatz.B2.prefix_order
#print axioms Collatz.B2.prefix_order
#check Collatz.B2.thin_unique
#print axioms Collatz.B2.thin_unique
#check Collatz.B2.single_prefix
#print axioms Collatz.B2.single_prefix
#check Collatz.B2.thin_bound
#print axioms Collatz.B2.thin_bound

-- 6.1  thm:V  Selection in a prescribed cell
#check Collatz.B2.selection_V
#print axioms Collatz.B2.selection_V
#check Collatz.B2.finite_V
#print axioms Collatz.B2.finite_V
#check Collatz.B2.reduction_V
#print axioms Collatz.B2.reduction_V
#check Collatz.B2.Scale.clocks
#print axioms Collatz.B2.Scale.clocks
#check Collatz.B2.Windows.layout
#print axioms Collatz.B2.Windows.layout
#check Collatz.B2.Scale.Good
#print axioms Collatz.B2.Scale.Good
#check Collatz.B2.Scale.choose
#print axioms Collatz.B2.Scale.choose
#check Collatz.B2.Scale.Good.absorb
#print axioms Collatz.B2.Scale.Good.absorb
#check Collatz.B2.Examples.switch
#print axioms Collatz.B2.Examples.switch
#check Collatz.B2.false_price
#print axioms Collatz.B2.false_price
#check Collatz.B2.settle
#print axioms Collatz.B2.settle
#check Collatz.B2.residual_windows
#print axioms Collatz.B2.residual_windows
#check Collatz.B2.residual_linear
#print axioms Collatz.B2.residual_linear
#check Collatz.B2.selection_linear
#print axioms Collatz.B2.selection_linear
#check Collatz.B2.Examples.H2_29
#print axioms Collatz.B2.Examples.H2_29
#check Collatz.B2.Examples.H3_29
#print axioms Collatz.B2.Examples.H3_29

-- 6.2  def:proxy  The comparison event
#check Collatz.B2.screen
#print axioms Collatz.B2.screen
#check Collatz.B2.proxy
#print axioms Collatz.B2.proxy
#check Collatz.B2.Layout.core
#print axioms Collatz.B2.Layout.core
#check Collatz.B2.Layout.Fixed
#print axioms Collatz.B2.Layout.Fixed
#check Collatz.B2.Layout.moves
#print axioms Collatz.B2.Layout.moves
#check Collatz.B2.moves.live
#print axioms Collatz.B2.moves.live
#check Collatz.B2.moves.level_le
#print axioms Collatz.B2.moves.level_le
#check Collatz.B2.early_record
#print axioms Collatz.B2.early_record
#check Collatz.B2.boundary_fixed
#print axioms Collatz.B2.boundary_fixed
#check Collatz.B2.proxy_iff
#print axioms Collatz.B2.proxy_iff
#check Collatz.B2.truncation
#print axioms Collatz.B2.truncation
#check Collatz.B2.Layout.regular
#print axioms Collatz.B2.Layout.regular
#check Collatz.B2.reserves
#print axioms Collatz.B2.reserves
#check Collatz.B2.barriers
#print axioms Collatz.B2.barriers

-- 6.3  lem:miss  Missed records
#check Collatz.B2.orbit_cover
#print axioms Collatz.B2.orbit_cover
#check Collatz.B2.orbit_live
#print axioms Collatz.B2.orbit_live
#check Collatz.B2.global_bound
#print axioms Collatz.B2.global_bound
#check Collatz.B2.middle_bound
#print axioms Collatz.B2.middle_bound
#check Collatz.B2.thin_cover
#print axioms Collatz.B2.thin_cover
#check Collatz.B2.miss_price
#print axioms Collatz.B2.miss_price
#check Collatz.B2.missed_linear
#print axioms Collatz.B2.missed_linear
#check Collatz.B2.moves.flow_complete
#print axioms Collatz.B2.moves.flow_complete
#check Collatz.B2.moves.live
#print axioms Collatz.B2.moves.live

-- 6.4  lem:veto  A suffix with sufficient gain
#check Collatz.B2.Veto
#print axioms Collatz.B2.Veto
#check Collatz.B2.Path.split_first
#print axioms Collatz.B2.Path.split_first
#check Collatz.B2.telescope
#print axioms Collatz.B2.telescope
#check Collatz.B2.large_suffix
#print axioms Collatz.B2.large_suffix
#check Collatz.B2.shortest_suffix
#print axioms Collatz.B2.shortest_suffix
#check Collatz.B2.witness
#print axioms Collatz.B2.witness
#check Collatz.B2.false_positive
#print axioms Collatz.B2.false_positive

-- 7.1  lem:offset  The first displacement
#check Collatz.B2.depth_identity
#print axioms Collatz.B2.depth_identity
#check Collatz.B2.depth_weight
#print axioms Collatz.B2.depth_weight
#check Collatz.B2.depth_offset
#print axioms Collatz.B2.depth_offset
#check Collatz.B2.num_injective
#print axioms Collatz.B2.num_injective
#check Collatz.B2.comparison_ratio
#print axioms Collatz.B2.comparison_ratio
#check Collatz.B2.input_total
#print axioms Collatz.B2.input_total
#check Collatz.B2.barrier_cost_count
#print axioms Collatz.B2.barrier_cost_count
#check Collatz.B2.signed_depth_identity
#print axioms Collatz.B2.signed_depth_identity
#check Collatz.B2.signed_depth_unique
#print axioms Collatz.B2.signed_depth_unique
#check Collatz.B2.depth_offset_fine
#print axioms Collatz.B2.depth_offset_fine
#check Collatz.B2.first_displacement
#print axioms Collatz.B2.first_displacement

-- 7.2  prop:long  Large shortening
#check Collatz.B2.long_image
#print axioms Collatz.B2.long_image
#check Collatz.B2.depth_transport
#print axioms Collatz.B2.depth_transport
#check Collatz.B2.same_depth
#print axioms Collatz.B2.same_depth
#check Collatz.B2.Windows.split_gap
#print axioms Collatz.B2.Windows.split_gap
#check Collatz.B2.DepthLaw.part
#print axioms Collatz.B2.DepthLaw.part
#check Collatz.B2.DepthLaw.one
#print axioms Collatz.B2.DepthLaw.one
#check Collatz.B2.DepthLaw.price
#print axioms Collatz.B2.DepthLaw.price
#check Collatz.B2.shortening_linear
#print axioms Collatz.B2.shortening_linear

-- 7.3  cor:short  An early cut
#check Collatz.B2.cut_barrier
#print axioms Collatz.B2.cut_barrier
#check Collatz.B2.prefix_rate
#print axioms Collatz.B2.prefix_rate
#check Collatz.B2.short_data
#print axioms Collatz.B2.short_data
#check Collatz.B2.Scale.Good.short
#print axioms Collatz.B2.Scale.Good.short
#check Collatz.B2.early_cut
#print axioms Collatz.B2.early_cut

-- 8.1  lem:initial  A polynomial list of initial states
#check Collatz.B2.short_data
#print axioms Collatz.B2.short_data
#check Collatz.B2.initialDifference
#print axioms Collatz.B2.initialDifference
#check Collatz.B2.alignedDifference
#print axioms Collatz.B2.alignedDifference
#check Collatz.B2.alignment
#print axioms Collatz.B2.alignment
#check Collatz.B2.smallTerm
#print axioms Collatz.B2.smallTerm
#check Collatz.B2.alignment_bound
#print axioms Collatz.B2.alignment_bound
#check Collatz.B2.mismatch
#print axioms Collatz.B2.mismatch
#check Collatz.B2.Candidate
#print axioms Collatz.B2.Candidate
#check Collatz.B2.startState
#print axioms Collatz.B2.startState
#check Collatz.B2.candidates
#print axioms Collatz.B2.candidates
#check Collatz.B2.candidates_card
#print axioms Collatz.B2.candidates_card
#check Collatz.B2.candidate_mem
#print axioms Collatz.B2.candidate_mem
#check Collatz.B2.competing_cover
#print axioms Collatz.B2.competing_cover

-- 8.2  lem:absorb  Cancellation
#check Collatz.B2.unique_odd_time
#print axioms Collatz.B2.unique_odd_time
#check Collatz.B2.Path.same_input
#print axioms Collatz.B2.Path.same_input
#check Collatz.B2.cancel_at
#print axioms Collatz.B2.cancel_at
#check Collatz.B2.protected_cancel
#print axioms Collatz.B2.protected_cancel
#check Collatz.B2.protected_time
#print axioms Collatz.B2.protected_time
#check Collatz.B2.no_balanced_run
#print axioms Collatz.B2.no_balanced_run

-- 8.3  lem:drift  Drift before the first test
#check Collatz.B2.State.step_holds
#print axioms Collatz.B2.State.step_holds
#check Collatz.B2.State.run_actual
#print axioms Collatz.B2.State.run_actual
#check Collatz.B2.State.run_drift
#print axioms Collatz.B2.State.run_drift
#check Collatz.B2.State.drift_tail
#print axioms Collatz.B2.State.drift_tail
#check Collatz.B2.State.allowed_card
#print axioms Collatz.B2.State.allowed_card
#check Collatz.B2.State.run_cost
#print axioms Collatz.B2.State.run_cost
#check Collatz.B2.Predictable.xi_lt_one
#print axioms Collatz.B2.Predictable.xi_lt_one
#check Collatz.B2.Predictable.moment_mean
#print axioms Collatz.B2.Predictable.moment_mean
#check Collatz.B2.Predictable.tail
#print axioms Collatz.B2.Predictable.tail
#check Collatz.B2.quiet_interval
#print axioms Collatz.B2.quiet_interval
#check Collatz.B2.few_hits
#print axioms Collatz.B2.few_hits
#check Collatz.B2.no_balanced_run
#print axioms Collatz.B2.no_balanced_run
#check Collatz.B2.warning_bound
#print axioms Collatz.B2.warning_bound
#check Collatz.B2.short_warning
#print axioms Collatz.B2.short_warning
#check Collatz.B2.prefix_drift
#print axioms Collatz.B2.prefix_drift
#check Collatz.B2.Scale.cube_price
#print axioms Collatz.B2.Scale.cube_price
#check Collatz.B2.strong_drift
#print axioms Collatz.B2.strong_drift

-- 8.4  lem:peel  Successive removal of terminal segments
#check Collatz.B2.Fits
#print axioms Collatz.B2.Fits
#check Collatz.B2.split_last
#print axioms Collatz.B2.split_last
#check Collatz.B2.earlier
#print axioms Collatz.B2.earlier
#check Collatz.B2.last_slice
#print axioms Collatz.B2.last_slice
#check Collatz.B2.peel_identity
#print axioms Collatz.B2.peel_identity
#check Collatz.B2.peel
#print axioms Collatz.B2.peel
#check Collatz.B2.Windows.from_gap
#print axioms Collatz.B2.Windows.from_gap
#check Collatz.B2.Spaced.fit
#print axioms Collatz.B2.Spaced.fit
#check Collatz.B2.signed_tests
#print axioms Collatz.B2.signed_tests
#check Collatz.B2.signed_peel
#print axioms Collatz.B2.signed_peel

-- 8.5  lem:flexible  An exterior depending on the count
#check Collatz.B2.flexible
#print axioms Collatz.B2.flexible
#check Collatz.B2.flexible_peel
#print axioms Collatz.B2.flexible_peel
#check Collatz.B2.signed_flexible
#print axioms Collatz.B2.signed_flexible
#check Collatz.B2.signed_peel
#print axioms Collatz.B2.signed_peel

-- 8.6  prop:second  A replacement of equal duration
#check Collatz.B2.State.offset_eq
#print axioms Collatz.B2.State.offset_eq
#check Collatz.B2.signed_exterior
#print axioms Collatz.B2.signed_exterior
#check Collatz.B2.replaceable
#print axioms Collatz.B2.replaceable
#check Collatz.B2.replace_image
#print axioms Collatz.B2.replace_image
#check Collatz.B2.equal_time
#print axioms Collatz.B2.equal_time
#check Collatz.B2.past_bound
#print axioms Collatz.B2.past_bound
#check Collatz.B2.replacement_law
#print axioms Collatz.B2.replacement_law
#check Collatz.B2.meeting_image
#print axioms Collatz.B2.meeting_image
#check Collatz.B2.shiftCover
#print axioms Collatz.B2.shiftCover
#check Collatz.B2.shiftCover_of_meeting
#print axioms Collatz.B2.shiftCover_of_meeting
#check Collatz.B2.displacement_bound
#print axioms Collatz.B2.displacement_bound
#check Collatz.B2.displacement_linear
#print axioms Collatz.B2.displacement_linear
#check Collatz.B2.competition_linear
#print axioms Collatz.B2.competition_linear
#check Collatz.B2.competition_law
#print axioms Collatz.B2.competition_law
#check Collatz.B2.Cut.hit
#print axioms Collatz.B2.Cut.hit
#check Collatz.B2.cell
#print axioms Collatz.B2.cell
#check Collatz.B2.tests_cell
#print axioms Collatz.B2.tests_cell
#check Collatz.B2.full
#print axioms Collatz.B2.full
#check Collatz.B2.peel
#print axioms Collatz.B2.peel
#check Collatz.B2.signed_peel
#print axioms Collatz.B2.signed_peel

-- 8.7  cor:local  A local estimate with observations
#check Collatz.B2.Layout.observes
#print axioms Collatz.B2.Layout.observes
#check Collatz.B2.observed_comparison
#print axioms Collatz.B2.observed_comparison
#check Collatz.B2.selection_V
#print axioms Collatz.B2.selection_V
#check Collatz.B2.fixed_mass
#print axioms Collatz.B2.fixed_mass
#check Collatz.B2.entropy_identity
#print axioms Collatz.B2.entropy_identity
#check Collatz.B2.count_transfer
#print axioms Collatz.B2.count_transfer
#check Collatz.B2.count_Aplus
#print axioms Collatz.B2.count_Aplus
#check Collatz.B2.Band.observed_Aplus
#print axioms Collatz.B2.Band.observed_Aplus
#check Collatz.B2.Band.reads_both
#print axioms Collatz.B2.Band.reads_both
#check Collatz.B2.Band.Matched.variation
#print axioms Collatz.B2.Band.Matched.variation

-- 8.8  lem:local-event  An event on a short interval of bits
#check Collatz.B2.fixed_middle
#print axioms Collatz.B2.fixed_middle
#check Collatz.B2.local_event
#print axioms Collatz.B2.local_event
#check Collatz.B2.local_linear
#print axioms Collatz.B2.local_linear
#check Collatz.B2.Windows.split_gap
#print axioms Collatz.B2.Windows.split_gap
#check Collatz.B2.Tails.reads
#print axioms Collatz.B2.Tails.reads
#check Collatz.B2.Tails.factor_middle
#print axioms Collatz.B2.Tails.factor_middle
#check Collatz.B2.Tails.interval_bound
#print axioms Collatz.B2.Tails.interval_bound
#check Collatz.B2.Tails.interval_law
#print axioms Collatz.B2.Tails.interval_law
#check Collatz.B2.Tails.place_law
#print axioms Collatz.B2.Tails.place_law

-- 8.9  prop:tail  The intercept tail in a cell
#check Collatz.B2.Tails.covered
#print axioms Collatz.B2.Tails.covered
#check Collatz.B2.Tails.moderate_add
#print axioms Collatz.B2.Tails.moderate_add
#check Collatz.B2.Tails.moderate_range
#print axioms Collatz.B2.Tails.moderate_range
#check Collatz.B2.Tails.height_bound
#print axioms Collatz.B2.Tails.height_bound
#check Collatz.B2.Tails.fixed_plunge
#print axioms Collatz.B2.Tails.fixed_plunge
#check Collatz.B2.Tails.plunge_cost
#print axioms Collatz.B2.Tails.plunge_cost
#check Collatz.B2.Tails.absorb_plunge
#print axioms Collatz.B2.Tails.absorb_plunge
#check Collatz.B2.Tails.large_range
#print axioms Collatz.B2.Tails.large_range
#check Collatz.B2.Tails.tail_probability
#print axioms Collatz.B2.Tails.tail_probability
#check Collatz.B2.Tails.intercept_tail
#print axioms Collatz.B2.Tails.intercept_tail
#check Collatz.B2.Layout.missed
#print axioms Collatz.B2.Layout.missed
#check Collatz.B2.Tails.inflated
#print axioms Collatz.B2.Tails.inflated
#check Collatz.B2.Tails.flow_shift
#print axioms Collatz.B2.Tails.flow_shift
#check Collatz.B2.Tails.large_potential
#print axioms Collatz.B2.Tails.large_potential
#check Collatz.B2.Tails.inflated_bound
#print axioms Collatz.B2.Tails.inflated_bound
#check Collatz.B2.grouped_linear
#print axioms Collatz.B2.grouped_linear

-- 9.1  cor:fair  Conditioning on future strings
#check Collatz.B2.Starts.last_iff
#print axioms Collatz.B2.Starts.last_iff
#check Collatz.B2.Starts.digits_test
#print axioms Collatz.B2.Starts.digits_test
#check Collatz.B2.Starts.count_bucket
#print axioms Collatz.B2.Starts.count_bucket
#check Collatz.B2.Starts.Slice.count
#print axioms Collatz.B2.Starts.Slice.count
#check Collatz.B2.Starts.Slice.tail
#print axioms Collatz.B2.Starts.Slice.tail
#check Collatz.B2.Starts.Slice.summed
#print axioms Collatz.B2.Starts.Slice.summed
#check Collatz.B2.Starts.Slice.summed_tail
#print axioms Collatz.B2.Starts.Slice.summed_tail
#check Collatz.B2.Starts.Transfer.sum
#print axioms Collatz.B2.Starts.Transfer.sum
#check Collatz.B2.Starts.mem_pool
#print axioms Collatz.B2.Starts.mem_pool
#check Collatz.B2.Starts.Ready.flat
#print axioms Collatz.B2.Starts.Ready.flat
#check Collatz.B2.Starts.Law.compare_set
#print axioms Collatz.B2.Starts.Law.compare_set
#check Collatz.B2.Starts.Law.pattern_tail
#print axioms Collatz.B2.Starts.Law.pattern_tail
#check Collatz.B2.Starts.Law.condition
#print axioms Collatz.B2.Starts.Law.condition
#check Collatz.B2.Starts.Law.card_lower
#print axioms Collatz.B2.Starts.Law.card_lower
#check Collatz.B2.Starts.Law.events
#print axioms Collatz.B2.Starts.Law.events
#check Collatz.B2.Starts.laws
#print axioms Collatz.B2.Starts.laws
#check Collatz.B2.Starts.transfer
#print axioms Collatz.B2.Starts.transfer
#check Collatz.B2.Starts.prepare
#print axioms Collatz.B2.Starts.prepare

-- 9.2  lem:killed  Survival under fair bits
#check Collatz.B2.Starts.root_step
#print axioms Collatz.B2.Starts.root_step
#check Collatz.B2.Starts.average_bdd
#print axioms Collatz.B2.Starts.average_bdd
#check Collatz.B2.Starts.weak_fair
#print axioms Collatz.B2.Starts.weak_fair
#check Collatz.B2.Starts.reserve
#print axioms Collatz.B2.Starts.reserve
#check Collatz.B2.Starts.contraction_lt
#print axioms Collatz.B2.Starts.contraction_lt
#check Collatz.B2.Starts.killed
#print axioms Collatz.B2.Starts.killed
#check Collatz.B2.Starts.fair_survival
#print axioms Collatz.B2.Starts.fair_survival
#check Collatz.B2.Starts.first_odd
#print axioms Collatz.B2.Starts.first_odd
#check Collatz.B2.Starts.continue_live
#print axioms Collatz.B2.Starts.continue_live
#check Collatz.B2.Starts.live_forced
#print axioms Collatz.B2.Starts.live_forced
#check Collatz.B2.Starts.free_decay
#print axioms Collatz.B2.Starts.free_decay

-- 10.1  thm:energy  Truncated energy and loss
#check Collatz.B2.EnergyStatement
#print axioms Collatz.B2.EnergyStatement
#check Collatz.B2.Energy.margin_prefix
#print axioms Collatz.B2.Energy.margin_prefix
#check Collatz.B2.Energy.term_prefix
#print axioms Collatz.B2.Energy.term_prefix
#check Collatz.B2.Energy.least_count
#print axioms Collatz.B2.Energy.least_count
#check Collatz.B2.Energy.coefficient_bounds
#print axioms Collatz.B2.Energy.coefficient_bounds
#check Collatz.B2.Energy.coefficient_size
#print axioms Collatz.B2.Energy.coefficient_size
#check Collatz.B2.Energy.layers
#print axioms Collatz.B2.Energy.layers
#check Collatz.B2.Energy.prefix_mass
#print axioms Collatz.B2.Energy.prefix_mass
#check Collatz.B2.Energy.Strip.weighted
#print axioms Collatz.B2.Energy.Strip.weighted
#check Collatz.B2.Energy.strip_error
#print axioms Collatz.B2.Energy.strip_error
#check Collatz.B2.Energy.shell_law
#print axioms Collatz.B2.Energy.shell_law
#check Collatz.B2.Energy.stock_estimate
#print axioms Collatz.B2.Energy.stock_estimate
#check Collatz.B2.Energy.trigger_exists
#print axioms Collatz.B2.Energy.trigger_exists
#check Collatz.B2.Energy.Trigger.many
#print axioms Collatz.B2.Energy.Trigger.many
#check Collatz.B2.Energy.loss_estimate
#print axioms Collatz.B2.Energy.loss_estimate
#check Collatz.B2.Energy.delay_estimate
#print axioms Collatz.B2.Energy.delay_estimate
#check Collatz.B2.Energy.Results
#print axioms Collatz.B2.Energy.Results
#check Collatz.B2.Energy.energy_law
#print axioms Collatz.B2.Energy.energy_law
#check Collatz.B2.Energy.Results.lower_margin
#print axioms Collatz.B2.Energy.Results.lower_margin
#check Collatz.B2.Energy.energy
#print axioms Collatz.B2.Energy.energy
#check Collatz.B2.Gaps.listMargin
#print axioms Collatz.B2.Gaps.listMargin
#check Collatz.B2.Gaps.list_margin_eq
#print axioms Collatz.B2.Gaps.list_margin_eq
#check Collatz.B2.Gaps.list_total
#print axioms Collatz.B2.Gaps.list_total
#check Collatz.B2.Exact.maximum_cast
#print axioms Collatz.B2.Exact.maximum_cast
#check Collatz.B2.Exact.accepts_iff
#print axioms Collatz.B2.Exact.accepts_iff
#check Collatz.B2.Exact.value_cast
#print axioms Collatz.B2.Exact.value_cast
#check Collatz.B2.Exact.row_cast
#print axioms Collatz.B2.Exact.row_cast
#check Collatz.B2.Exact.evaluate_cast
#print axioms Collatz.B2.Exact.evaluate_cast

-- 10.2  prop:period  The full period
#check Collatz.B2.Energy.board
#print axioms Collatz.B2.Energy.board
#check Collatz.B2.Energy.active_sum
#print axioms Collatz.B2.Energy.active_sum
#check Collatz.B2.Energy.attained
#print axioms Collatz.B2.Energy.attained
#check Collatz.B2.Energy.inject
#print axioms Collatz.B2.Energy.inject
#check Collatz.B2.Energy.price_entry
#print axioms Collatz.B2.Energy.price_entry
#check Collatz.B2.Energy.least_iff
#print axioms Collatz.B2.Energy.least_iff
#check Collatz.B2.Energy.whole_period
#print axioms Collatz.B2.Energy.whole_period
#check Collatz.B2.Energy.table_at_one
#print axioms Collatz.B2.Energy.table_at_one
#check Collatz.B2.Energy.fixed_value
#print axioms Collatz.B2.Energy.fixed_value
#check Collatz.B2.Energy.omit_fixed
#print axioms Collatz.B2.Energy.omit_fixed
#check Collatz.B2.Energy.board_lower
#print axioms Collatz.B2.Energy.board_lower
#check Collatz.B2.Energy.oldLoss
#print axioms Collatz.B2.Energy.oldLoss
#check Collatz.B2.Energy.partial_loss
#print axioms Collatz.B2.Energy.partial_loss
#check Collatz.B2.Energy.scale_lower
#print axioms Collatz.B2.Energy.scale_lower
#check Collatz.B2.Energy.table_gain
#print axioms Collatz.B2.Energy.table_gain
