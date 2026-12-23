module

import Collatz

/-!
# First Descent from Shifted Powers under the Collatz Map

Main theorems I, II and III, both shifts, oscillations, the natural boundary and the polynomial examples.
Run `lake env lean Audit/Main.lean` in this project.
-/

-- 1.1  thm:rates  Main Theorem I, survival and recovery
#check Collatz.Passage.after
#print axioms Collatz.Passage.after
#check Collatz.Passage.clock
#print axioms Collatz.Passage.clock
#check Collatz.Passage.first_shift
#print axioms Collatz.Passage.first_shift
#check Collatz.Passage.first_condition
#print axioms Collatz.Passage.first_condition
#check Collatz.Passage.denominators
#print axioms Collatz.Passage.denominators
#check Collatz.Passage.introduction
#print axioms Collatz.Passage.introduction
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
#check Collatz.Rates.gap
#print axioms Collatz.Rates.gap
#check Collatz.Rates.entropy_gap
#print axioms Collatz.Rates.entropy_gap
#check Collatz.Rates.higher_separation
#print axioms Collatz.Rates.higher_separation
#check Collatz.Rates.conditional_counts
#print axioms Collatz.Rates.conditional_counts
#check Collatz.Rates.numerical_transition
#print axioms Collatz.Rates.numerical_transition
#check Collatz.Rates.cube_gap
#print axioms Collatz.Rates.cube_gap
#check Collatz.Passage.first_zero
#print axioms Collatz.Passage.first_zero
#check Collatz.Passage.at_zero
#print axioms Collatz.Passage.at_zero

-- 3.18  cor:recovery  Recovery at the lowest endpoint
#check Collatz.Rates.Lowest
#print axioms Collatz.Rates.Lowest
#check Collatz.Rates.lowest_lower
#print axioms Collatz.Rates.lowest_lower
#check Collatz.Rates.lowest_recovery
#print axioms Collatz.Rates.lowest_recovery
#check Collatz.Rates.recovery_probability
#print axioms Collatz.Rates.recovery_probability
#check Collatz.Passage.recovered_eq
#print axioms Collatz.Passage.recovered_eq

-- 4.6  thm:squareprofile  Square profiles, Main Theorem II(a)
#check Collatz.SquareProfile.high_profile
#print axioms Collatz.SquareProfile.high_profile
#check Collatz.SquareProfile.safe_profile
#print axioms Collatz.SquareProfile.safe_profile
#check Collatz.SquareProfile.A₂_formula
#print axioms Collatz.SquareProfile.A₂_formula
#check Collatz.SquareProfile.A₂_pos
#print axioms Collatz.SquareProfile.A₂_pos
#check Collatz.SquareProfile.endpoint_total
#print axioms Collatz.SquareProfile.endpoint_total
#check Collatz.SquareProfile.survival_total
#print axioms Collatz.SquareProfile.survival_total
#check Collatz.Sampling.square_raw_cell
#print axioms Collatz.Sampling.square_raw_cell
#check Collatz.SquareProfile.observed_sum
#print axioms Collatz.SquareProfile.observed_sum
#check Collatz.SquareProfile.prediction_sum
#print axioms Collatz.SquareProfile.prediction_sum
#check Collatz.SquareProfile.error_sum
#print axioms Collatz.SquareProfile.error_sum

-- 5.5  thm:profile  Higher-degree profiles, Main Theorem II(b)
#check Collatz.HigherProfile.coeff_eq
#print axioms Collatz.HigherProfile.coeff_eq
#check Collatz.HigherProfile.cutoff_negligible
#print axioms Collatz.HigherProfile.cutoff_negligible
#check Collatz.HigherProfile.joint_high
#print axioms Collatz.HigherProfile.joint_high
#check Collatz.HigherProfile.joint_safe
#print axioms Collatz.HigherProfile.joint_safe
#check Collatz.HigherProfile.endpoint_profile
#print axioms Collatz.HigherProfile.endpoint_profile
#check Collatz.HigherProfile.survival_profile
#print axioms Collatz.HigherProfile.survival_profile
#check Collatz.Sampling.raw_cell
#print axioms Collatz.Sampling.raw_cell
#check Collatz.HigherProfile.actual_sum
#print axioms Collatz.HigherProfile.actual_sum
#check Collatz.HigherProfile.model_sum
#print axioms Collatz.HigherProfile.model_sum

-- 6.2  cor:valuation  Conditional laws, Main Theorem II(c)
#check Collatz.Sampling.conditional_cell
#print axioms Collatz.Sampling.conditional_cell
#check Collatz.Sampling.square_cell
#print axioms Collatz.Sampling.square_cell
#check Collatz.SquareProfile.high_valuation
#print axioms Collatz.SquareProfile.high_valuation
#check Collatz.SquareProfile.safe_valuation
#print axioms Collatz.SquareProfile.safe_valuation
#check Collatz.SquareProfile.left_support
#print axioms Collatz.SquareProfile.left_support
#check Collatz.SquareProfile.independence
#print axioms Collatz.SquareProfile.independence
#check Collatz.HigherProfile.valuation
#print axioms Collatz.HigherProfile.valuation
#check Collatz.HigherProfile.valuation_grid
#print axioms Collatz.HigherProfile.valuation_grid
#check Collatz.HigherProfile.normal
#print axioms Collatz.HigherProfile.normal
#check Collatz.HigherProfile.concentration
#print axioms Collatz.HigherProfile.concentration
#check Collatz.HigherProfile.independent
#print axioms Collatz.HigherProfile.independent
#check Collatz.SquareProfile.conditional_sum
#print axioms Collatz.SquareProfile.conditional_sum
#check Collatz.HigherProfile.law_sum
#print axioms Collatz.HigherProfile.law_sum
#check Collatz.HigherProfile.law_mass
#print axioms Collatz.HigherProfile.law_mass
#check Collatz.SquareProfile.excess
#print axioms Collatz.SquareProfile.excess
#check Collatz.SquareProfile.high_excess
#print axioms Collatz.SquareProfile.high_excess
#check Collatz.HigherProfile.excess
#print axioms Collatz.HigherProfile.excess
#check Collatz.HigherProfile.high_excess
#print axioms Collatz.HigherProfile.high_excess

-- 6.3  prop:atoms  Atoms and jump sizes
#check Collatz.Oscillation.maximum_law
#print axioms Collatz.Oscillation.maximum_law
#check Collatz.Oscillation.noRise_eq
#print axioms Collatz.Oscillation.noRise_eq
#check Collatz.Oscillation.anchor_pos
#print axioms Collatz.Oscillation.anchor_pos
#check Collatz.Oscillation.atoms_Iio
#print axioms Collatz.Oscillation.atoms_Iio
#check Collatz.Oscillation.curve_formula
#print axioms Collatz.Oscillation.curve_formula
#check Collatz.Oscillation.curve_strict
#print axioms Collatz.Oscillation.curve_strict
#check Collatz.Oscillation.curve_left
#print axioms Collatz.Oscillation.curve_left
#check Collatz.Oscillation.curve_right
#print axioms Collatz.Oscillation.curve_right
#check Collatz.Oscillation.jumps_pos
#print axioms Collatz.Oscillation.jumps_pos
#check Collatz.Oscillation.jump_formula
#print axioms Collatz.Oscillation.jump_formula
#check Collatz.Oscillation.jump_asymptotic
#print axioms Collatz.Oscillation.jump_asymptotic
#check Collatz.Oscillation.jump_total
#print axioms Collatz.Oscillation.jump_total
#check Collatz.Oscillation.peak_split
#print axioms Collatz.Oscillation.peak_split
#check Collatz.Oscillation.positiveLaw_apply
#print axioms Collatz.Oscillation.positiveLaw_apply
#check Collatz.Oscillation.atoms_zero
#print axioms Collatz.Oscillation.atoms_zero
#check Collatz.Oscillation.base_pos
#print axioms Collatz.Oscillation.base_pos
#check Collatz.Oscillation.curve_eq
#print axioms Collatz.Oscillation.curve_eq
#check Collatz.Oscillation.jumps_sum
#print axioms Collatz.Oscillation.jumps_sum
#check Collatz.Boundary.fairCell_limit
#print axioms Collatz.Boundary.fairCell_limit
#check Collatz.Boundary.fairCell_sum
#print axioms Collatz.Boundary.fairCell_sum
#check Collatz.Boundary.fair_scaled
#print axioms Collatz.Boundary.fair_scaled
#check Collatz.Boundary.square_to_fair
#print axioms Collatz.Boundary.square_to_fair

-- 6.4  cor:jumps  Jumps and the mean
#check Collatz.Oscillation.phase_approx
#print axioms Collatz.Oscillation.phase_approx
#check Collatz.Oscillation.profile_bounds
#print axioms Collatz.Oscillation.profile_bounds
#check Collatz.Oscillation.profile_right
#print axioms Collatz.Oscillation.profile_right
#check Collatz.Oscillation.unweighted
#print axioms Collatz.Oscillation.unweighted
#check Collatz.Oscillation.unweighted_jump
#print axioms Collatz.Oscillation.unweighted_jump
#check Collatz.Oscillation.distinct_limits
#print axioms Collatz.Oscillation.distinct_limits
#check Collatz.Oscillation.uniform_Ico
#print axioms Collatz.Oscillation.uniform_Ico
#check Collatz.Oscillation.integral_atoms
#print axioms Collatz.Oscillation.integral_atoms
#check Collatz.Oscillation.cesaro
#print axioms Collatz.Oscillation.cesaro
#check Collatz.Oscillation.mean_formula
#print axioms Collatz.Oscillation.mean_formula
#check Collatz.Oscillation.curve_bounds
#print axioms Collatz.Oscillation.curve_bounds
#check Collatz.Oscillation.factorA_pos
#print axioms Collatz.Oscillation.factorA_pos
#check Collatz.Oscillation.factorL_pos
#print axioms Collatz.Oscillation.factorL_pos

-- 6.5  cor:gaps  Covering numbers and empirical law
#check Collatz.Oscillation.limits_eq
#print axioms Collatz.Oscillation.limits_eq
#check Collatz.Oscillation.limits_compact
#print axioms Collatz.Oscillation.limits_compact
#check Collatz.Oscillation.limits_perfect
#print axioms Collatz.Oscillation.limits_perfect
#check Collatz.Oscillation.limits_null
#print axioms Collatz.Oscillation.limits_null
#check Collatz.Oscillation.lower_number
#print axioms Collatz.Oscillation.lower_number
#check Collatz.Oscillation.upper_number
#print axioms Collatz.Oscillation.upper_number
#check Collatz.Oscillation.square_cover
#print axioms Collatz.Oscillation.square_cover
#check Collatz.Oscillation.higher_cover
#print axioms Collatz.Oscillation.higher_cover
#check Collatz.Oscillation.square_dimension
#print axioms Collatz.Oscillation.square_dimension
#check Collatz.Oscillation.higher_dimension
#print axioms Collatz.Oscillation.higher_dimension
#check Collatz.Oscillation.singular_continuous
#print axioms Collatz.Oscillation.singular_continuous
#check Collatz.Oscillation.limit_pair
#print axioms Collatz.Oscillation.limit_pair
#check Collatz.Oscillation.missing_gap
#print axioms Collatz.Oscillation.missing_gap
#check Collatz.Oscillation.empirical_limit
#print axioms Collatz.Oscillation.empirical_limit

-- 6.6  lem:abel  Three Abel limits
#check Collatz.Boundary.HasMean
#print axioms Collatz.Boundary.HasMean
#check Collatz.Boundary.cesaro_abel
#print axioms Collatz.Boundary.cesaro_abel
#check Collatz.Boundary.weighted_mean
#print axioms Collatz.Boundary.weighted_mean
#check Collatz.Boundary.series_weighted
#print axioms Collatz.Boundary.series_weighted
#check Collatz.Boundary.rootWeight
#print axioms Collatz.Boundary.rootWeight
#check Collatz.Boundary.root_comparison
#print axioms Collatz.Boundary.root_comparison
#check Collatz.Boundary.root_weight_limit
#print axioms Collatz.Boundary.root_weight_limit
#check Collatz.Boundary.root_abel
#print axioms Collatz.Boundary.root_abel
#check Collatz.Boundary.logWeight
#print axioms Collatz.Boundary.logWeight
#check Collatz.Boundary.log_abel
#print axioms Collatz.Boundary.log_abel
#check Collatz.Boundary.geometric_of_bounded
#print axioms Collatz.Boundary.geometric_of_bounded

-- 6.7  thm:boundary  Natural boundary of the survival series
#check Collatz.Boundary.generating
#print axioms Collatz.Boundary.generating
#check Collatz.Boundary.summable_iff
#print axioms Collatz.Boundary.summable_iff
#check Collatz.Boundary.analytic_inside
#print axioms Collatz.Boundary.analytic_inside
#check Collatz.Boundary.firstBlock
#print axioms Collatz.Boundary.firstBlock
#check Collatz.Boundary.renewal
#print axioms Collatz.Boundary.renewal
#check Collatz.Boundary.fairSeries
#print axioms Collatz.Boundary.fairSeries
#check Collatz.Boundary.fair_summable
#print axioms Collatz.Boundary.fair_summable
#check Collatz.Boundary.fair_ne_zero
#print axioms Collatz.Boundary.fair_ne_zero
#check Collatz.Boundary.character
#print axioms Collatz.Boundary.character
#check Collatz.Boundary.direction
#print axioms Collatz.Boundary.direction
#check Collatz.Boundary.character_phase
#print axioms Collatz.Boundary.character_phase
#check Collatz.Boundary.point
#print axioms Collatz.Boundary.point
#check Collatz.Boundary.transform
#print axioms Collatz.Boundary.transform
#check Collatz.Boundary.wave_transform
#print axioms Collatz.Boundary.wave_transform
#check Collatz.Boundary.term_transform
#print axioms Collatz.Boundary.term_transform
#check Collatz.Boundary.transform_eq
#print axioms Collatz.Boundary.transform_eq
#check Collatz.Boundary.transform_ne
#print axioms Collatz.Boundary.transform_ne
#check Collatz.Boundary.twisted_average
#print axioms Collatz.Boundary.twisted_average
#check Collatz.Boundary.radial_limit
#print axioms Collatz.Boundary.radial_limit
#check Collatz.Boundary.dense_points
#print axioms Collatz.Boundary.dense_points
#check Collatz.Boundary.unbounded
#print axioms Collatz.Boundary.unbounded
#check Collatz.Boundary.natural_boundary
#print axioms Collatz.Boundary.natural_boundary
#check Collatz.Boundary.gf
#print axioms Collatz.Boundary.gf
#check Collatz.Boundary.Converges
#print axioms Collatz.Boundary.Converges
#check Collatz.Boundary.Circle
#print axioms Collatz.Boundary.Circle
#check Collatz.Boundary.Singular
#print axioms Collatz.Boundary.Singular
#check Collatz.Boundary.UnboundedAt
#print axioms Collatz.Boundary.UnboundedAt
#check Collatz.Boundary.Converges.continuous
#print axioms Collatz.Boundary.Converges.continuous
#check Collatz.Boundary.Converges.euler
#print axioms Collatz.Boundary.Converges.euler
#check Collatz.Boundary.RegularSize.uniform
#print axioms Collatz.Boundary.RegularSize.uniform
#check Collatz.Boundary.coefficient_order
#print axioms Collatz.Boundary.coefficient_order
#check Collatz.Boundary.OffOrbit
#print axioms Collatz.Boundary.OffOrbit
#check Collatz.Boundary.trig_dense
#print axioms Collatz.Boundary.trig_dense
#check Collatz.Boundary.monomial_phase
#print axioms Collatz.Boundary.monomial_phase
#check Collatz.Boundary.outside_mean
#print axioms Collatz.Boundary.outside_mean
#check Collatz.Boundary.outside_profile
#print axioms Collatz.Boundary.outside_profile
#check Collatz.Boundary.higher_off
#print axioms Collatz.Boundary.higher_off
#check Collatz.Boundary.rescaled
#print axioms Collatz.Boundary.rescaled
#check Collatz.Boundary.square_size
#print axioms Collatz.Boundary.square_size
#check Collatz.Boundary.RegularSize.closed
#print axioms Collatz.Boundary.RegularSize.closed
#check Collatz.Boundary.square_deriv
#print axioms Collatz.Boundary.square_deriv
#check Collatz.Boundary.square_constant_ne
#print axioms Collatz.Boundary.square_constant_ne
#check Collatz.Boundary.square_off
#print axioms Collatz.Boundary.square_off
#check Collatz.Boundary.square_unbounded
#print axioms Collatz.Boundary.square_unbounded
#check Collatz.Boundary.square_circle
#print axioms Collatz.Boundary.square_circle
#check Collatz.Boundary.direction_pow
#print axioms Collatz.Boundary.direction_pow
#check Collatz.Boundary.orbit_negative
#print axioms Collatz.Boundary.orbit_negative
#check Collatz.Boundary.gf_conj
#print axioms Collatz.Boundary.gf_conj
#check Collatz.Boundary.higher_negative
#print axioms Collatz.Boundary.higher_negative
#check Collatz.Boundary.square_negative
#print axioms Collatz.Boundary.square_negative
#check Collatz.Boundary.not_ordered_on_or_outside
#print axioms Collatz.Boundary.not_ordered_on_or_outside
#check Collatz.Boundary.Circle.not_ordered_outside
#print axioms Collatz.Boundary.Circle.not_ordered_outside
#check Collatz.Boundary.phaseCoeff
#print axioms Collatz.Boundary.phaseCoeff
#check Collatz.Boundary.phaseCoeff_neg
#print axioms Collatz.Boundary.phaseCoeff_neg
#check Collatz.Boundary.rayPoint
#print axioms Collatz.Boundary.rayPoint
#check Collatz.Boundary.phaseCoeff_formula
#print axioms Collatz.Boundary.phaseCoeff_formula
#check Collatz.Boundary.phaseCoeff_order
#print axioms Collatz.Boundary.phaseCoeff_order
#check Collatz.Boundary.higher_radial_int
#print axioms Collatz.Boundary.higher_radial_int
#check Collatz.Boundary.square_radial_int
#print axioms Collatz.Boundary.square_radial_int

-- 6.8  cor:holder  Sharp boundary regularity for squares
#check Collatz.Boundary.radial_continuous
#print axioms Collatz.Boundary.radial_continuous
#check Collatz.Boundary.radial_project
#print axioms Collatz.Boundary.radial_project
#check Collatz.Boundary.radial_cusp
#print axioms Collatz.Boundary.radial_cusp
#check Collatz.Boundary.square_cusp
#print axioms Collatz.Boundary.square_cusp
#check Collatz.Boundary.cusp_negative
#print axioms Collatz.Boundary.cusp_negative
#check Collatz.Boundary.RegularSize.cusp_zero
#print axioms Collatz.Boundary.RegularSize.cusp_zero
#check Collatz.Boundary.power_difference
#print axioms Collatz.Boundary.power_difference
#check Collatz.Boundary.series_difference
#print axioms Collatz.Boundary.series_difference
#check Collatz.Boundary.holder_of_cusp
#print axioms Collatz.Boundary.holder_of_cusp
#check Collatz.Boundary.square_holder
#print axioms Collatz.Boundary.square_holder
#check Collatz.Boundary.cusp_sharp
#print axioms Collatz.Boundary.cusp_sharp
#check Collatz.Boundary.square_sharp
#print axioms Collatz.Boundary.square_sharp

-- 6.9  cor:conditional-boundary  The conditional probability series
#check Collatz.Boundary.curveCoeff
#print axioms Collatz.Boundary.curveCoeff
#check Collatz.Boundary.curveCoeff_zero
#print axioms Collatz.Boundary.curveCoeff_zero
#check Collatz.Boundary.curveCoeff_jumps
#print axioms Collatz.Boundary.curveCoeff_jumps
#check Collatz.Boundary.direction_not_one
#print axioms Collatz.Boundary.direction_not_one
#check Collatz.Boundary.curveCoeff_sign
#print axioms Collatz.Boundary.curveCoeff_sign
#check Collatz.Boundary.curveCoeff_ne
#print axioms Collatz.Boundary.curveCoeff_ne
#check Collatz.Boundary.ratioTwisted_average
#print axioms Collatz.Boundary.ratioTwisted_average
#check Collatz.Boundary.conditional_inside
#print axioms Collatz.Boundary.conditional_inside
#check Collatz.Boundary.clock
#print axioms Collatz.Boundary.clock
#check Collatz.Boundary.clock_limit
#print axioms Collatz.Boundary.clock_limit
#check Collatz.Boundary.radial_of_ratio
#print axioms Collatz.Boundary.radial_of_ratio
#check Collatz.Boundary.conditional_radial
#print axioms Collatz.Boundary.conditional_radial
#check Collatz.Boundary.conditional_negative
#print axioms Collatz.Boundary.conditional_negative
#check Collatz.Boundary.conditional_off
#print axioms Collatz.Boundary.conditional_off
#check Collatz.Boundary.conditional_unbounded
#print axioms Collatz.Boundary.conditional_unbounded
#check Collatz.Boundary.conditional_circle
#print axioms Collatz.Boundary.conditional_circle
#check Collatz.Boundary.conditional_radial_int
#print axioms Collatz.Boundary.conditional_radial_int

-- 7.5  thm:minus  Survival and endpoints for the second shift
#check Collatz.FixedPrefix.second_survival
#print axioms Collatz.FixedPrefix.second_survival
#check Collatz.FixedPrefix.odd_endpoint
#print axioms Collatz.FixedPrefix.odd_endpoint
#check Collatz.ShiftComparison.survival_ratio
#print axioms Collatz.ShiftComparison.survival_ratio
#check Collatz.ShiftComparison.higher_ratio
#print axioms Collatz.ShiftComparison.higher_ratio
#check Collatz.ShiftComparison.conditional_order
#print axioms Collatz.ShiftComparison.conditional_order
#check Collatz.ShiftComparison.second_square
#print axioms Collatz.ShiftComparison.second_square
#check Collatz.ShiftComparison.second_square_conditional
#print axioms Collatz.ShiftComparison.second_square_conditional
#check Collatz.ShiftComparison.survival_order
#print axioms Collatz.ShiftComparison.survival_order
#check Collatz.ShiftComparison.endpoint_order
#print axioms Collatz.ShiftComparison.endpoint_order
#check Collatz.ShiftComparison.second_square_order
#print axioms Collatz.ShiftComparison.second_square_order
#check Collatz.Passage.second_shift
#print axioms Collatz.Passage.second_shift
#check Collatz.Passage.second_condition
#print axioms Collatz.Passage.second_condition

-- 7.6  cor:transfer  Transfer from squares and the second shift
#check Collatz.Boundary.Tracks
#print axioms Collatz.Boundary.Tracks
#check Collatz.Boundary.Tracks.error
#print axioms Collatz.Boundary.Tracks.error
#check Collatz.Boundary.Tracks.regular
#print axioms Collatz.Boundary.Tracks.regular
#check Collatz.Boundary.Tracks.budget_limit
#print axioms Collatz.Boundary.Tracks.budget_limit
#check Collatz.Boundary.Tracks.uniform
#print axioms Collatz.Boundary.Tracks.uniform
#check Collatz.Boundary.Tracks.transmit
#print axioms Collatz.Boundary.Tracks.transmit
#check Collatz.Boundary.Tracks.radial
#print axioms Collatz.Boundary.Tracks.radial
#check Collatz.Boundary.Tracks.negative
#print axioms Collatz.Boundary.Tracks.negative
#check Collatz.Boundary.Tracks.off
#print axioms Collatz.Boundary.Tracks.off
#check Collatz.Boundary.Tracks.unbounded
#print axioms Collatz.Boundary.Tracks.unbounded
#check Collatz.Boundary.Tracks.circle
#print axioms Collatz.Boundary.Tracks.circle
#check Collatz.Boundary.Tracks.cusp
#print axioms Collatz.Boundary.Tracks.cusp
#check Collatz.Boundary.Tracks.holder
#print axioms Collatz.Boundary.Tracks.holder
#check Collatz.Boundary.Tracks.sharp
#print axioms Collatz.Boundary.Tracks.sharp
#check Collatz.Boundary.second_tracks
#print axioms Collatz.Boundary.second_tracks
#check Collatz.Boundary.fair_tracks
#print axioms Collatz.Boundary.fair_tracks

-- 7.7  cor:odd-fair  Exact survival in odd degree
#check Collatz.FixedPrefix.survival_only
#print axioms Collatz.FixedPrefix.survival_only
#check Collatz.FixedPrefix.odd_layer
#print axioms Collatz.FixedPrefix.odd_layer
#check Collatz.Boundary.first_bit
#print axioms Collatz.Boundary.first_bit
#check Collatz.Boundary.empty_mass
#print axioms Collatz.Boundary.empty_mass
#check Collatz.Boundary.one_bit_chance
#print axioms Collatz.Boundary.one_bit_chance
#check Collatz.Boundary.odd_second_survival
#print axioms Collatz.Boundary.odd_second_survival
#check Collatz.Boundary.odd_second_path
#print axioms Collatz.Boundary.odd_second_path
#check Collatz.Boundary.odd_second_series
#print axioms Collatz.Boundary.odd_second_series

-- 8.1  thm:general  Polynomial starts, Main Theorem III
#check Collatz.Local.polynomial
#print axioms Collatz.Local.polynomial
#check Collatz.Local.Starts.transfer
#print axioms Collatz.Local.Starts.transfer
#check Collatz.Local.Starts.haar
#print axioms Collatz.Local.Starts.haar
#check Collatz.Local.survival_positive
#print axioms Collatz.Local.survival_positive
#check Collatz.Local.optimum
#print axioms Collatz.Local.optimum
#check Collatz.Local.bias_rate
#print axioms Collatz.Local.bias_rate
#check Collatz.Local.light_survival
#print axioms Collatz.Local.light_survival
#check Collatz.Local.heavy_survival
#print axioms Collatz.Local.heavy_survival
#check Collatz.Local.poly_rate
#print axioms Collatz.Local.poly_rate
#check Collatz.Local.strict_improvement
#print axioms Collatz.Local.strict_improvement
#check Collatz.Local.boundary_rate
#print axioms Collatz.Local.boundary_rate
#check Collatz.Local.strict_ratio
#print axioms Collatz.Local.strict_ratio
#check Collatz.Local.Partition.survival_constant
#print axioms Collatz.Local.Partition.survival_constant
#check Collatz.Local.jointCoeff_safe
#print axioms Collatz.Local.jointCoeff_safe
#check Collatz.Local.no_regular
#print axioms Collatz.Local.no_regular
#check Collatz.Local.eventually_zero
#print axioms Collatz.Local.eventually_zero
#check Collatz.Passage.polynomial
#print axioms Collatz.Passage.polynomial
#check Collatz.Passage.polynomial_condition
#print axioms Collatz.Passage.polynomial_condition

-- 8.3  prop:polymoment  Endpoint moments
#check Collatz.Local.Starts.moment
#print axioms Collatz.Local.Starts.moment
#check Collatz.Local.Zoom.moment_eq
#print axioms Collatz.Local.Zoom.moment_eq
#check Collatz.Local.moment_layers
#print axioms Collatz.Local.moment_layers
#check Collatz.Local.largest_moment
#print axioms Collatz.Local.largest_moment
#check Collatz.Local.endpoint_moment
#print axioms Collatz.Local.endpoint_moment

-- 8.5  cor:simple  Endpoint comparison
#check Collatz.Local.simple_weights
#print axioms Collatz.Local.simple_weights
#check Collatz.Local.simple_endpoint
#print axioms Collatz.Local.simple_endpoint
#check Collatz.Local.Partition.endpoint_constant
#print axioms Collatz.Local.Partition.endpoint_constant
#check Collatz.Local.jointCoeff_high
#print axioms Collatz.Local.jointCoeff_high

-- 8.6  cor:cubics  Three cubics
#check Collatz.Local.three_cubics
#print axioms Collatz.Local.three_cubics
#check Collatz.Local.cubic_limits
#print axioms Collatz.Local.cubic_limits
#check Collatz.Local.cubic_simple
#print axioms Collatz.Local.cubic_simple
#check Collatz.Local.cubic_active
#print axioms Collatz.Local.cubic_active
#check Collatz.Local.cubic_regular
#print axioms Collatz.Local.cubic_regular
#check Collatz.Local.shifted_one
#print axioms Collatz.Local.shifted_one
#check Collatz.Local.shifted_two
#print axioms Collatz.Local.shifted_two
#check Collatz.Local.shifted_one_regular
#print axioms Collatz.Local.shifted_one_regular
#check Collatz.Local.shifted_two_regular
#print axioms Collatz.Local.shifted_two_regular
#check Collatz.Local.shifted_improvement
#print axioms Collatz.Local.shifted_improvement
#check Collatz.Local.shifts_moment
#print axioms Collatz.Local.shifts_moment
#check Collatz.Local.two_shifts
#print axioms Collatz.Local.two_shifts
#check Collatz.Local.power_optimizer
#print axioms Collatz.Local.power_optimizer
#check Collatz.Local.threshold_power
#print axioms Collatz.Local.threshold_power

-- 8.7  cor:poly-boundary  Natural boundary for polynomial starts
#check Collatz.Boundary.actual_nonnegative
#print axioms Collatz.Boundary.actual_nonnegative
#check Collatz.Boundary.strict_tracks
#print axioms Collatz.Boundary.strict_tracks
#check Collatz.Boundary.cubic_tracks
#print axioms Collatz.Boundary.cubic_tracks
#check Collatz.Boundary.cubic_circle
#print axioms Collatz.Boundary.cubic_circle
