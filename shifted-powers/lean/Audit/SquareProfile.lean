module

import Collatz.SquareProfile.Independence

/-! Endpoint and survival profiles for squares, with both conditional valuation laws. -/

#check Collatz.SquareProfile.layer_formula
#print axioms Collatz.SquareProfile.layer_formula

#check Collatz.SquareProfile.layer_size
#print axioms Collatz.SquareProfile.layer_size

#check Collatz.SquareProfile.layer_total
#print axioms Collatz.SquareProfile.layer_total

#check Collatz.SquareProfile.joint_box
#print axioms Collatz.SquareProfile.joint_box

#check Collatz.SquareProfile.joint_total
#print axioms Collatz.SquareProfile.joint_total

#check Collatz.SquareProfile.joint_zero
#print axioms Collatz.SquareProfile.joint_zero

#check Collatz.SquareProfile.joint_upper
#print axioms Collatz.SquareProfile.joint_upper

#check Collatz.SquareProfile.array_sum
#print axioms Collatz.SquareProfile.array_sum

#check Collatz.SquareProfile.omitted_weight
#print axioms Collatz.SquareProfile.omitted_weight

#check Collatz.SquareProfile.omitted_bound
#print axioms Collatz.SquareProfile.omitted_bound

#check Collatz.SquareProfile.tail_sum
#print axioms Collatz.SquareProfile.tail_sum

#check Collatz.SquareProfile.part_height
#print axioms Collatz.SquareProfile.part_height

#check Collatz.SquareProfile.joint_cell
#print axioms Collatz.SquareProfile.joint_cell

#check Collatz.SquareProfile.phase_exact
#print axioms Collatz.SquareProfile.phase_exact

#check Collatz.SquareProfile.phase_bounds
#print axioms Collatz.SquareProfile.phase_bounds

#check Collatz.SquareProfile.tilted_joint
#print axioms Collatz.SquareProfile.tilted_joint

#check Collatz.SquareProfile.compatible
#print axioms Collatz.SquareProfile.compatible

#check Collatz.SquareProfile.high_atom
#print axioms Collatz.SquareProfile.high_atom

#check Collatz.SquareProfile.stays_iff
#print axioms Collatz.SquareProfile.stays_iff

#check Collatz.SquareProfile.safe_kernel
#print axioms Collatz.SquareProfile.safe_kernel

#check Collatz.SquareProfile.retained
#print axioms Collatz.SquareProfile.retained

#check Collatz.SquareProfile.free_grows
#print axioms Collatz.SquareProfile.free_grows

#check Collatz.SquareProfile.high_limit
#print axioms Collatz.SquareProfile.high_limit

#check Collatz.SquareProfile.safe_limit
#print axioms Collatz.SquareProfile.safe_limit

#check Collatz.SquareProfile.launch_pos
#print axioms Collatz.SquareProfile.launch_pos

#check Collatz.SquareProfile.profile_growth
#print axioms Collatz.SquareProfile.profile_growth

#check Collatz.SquareProfile.scaled_profile
#print axioms Collatz.SquareProfile.scaled_profile

#check Collatz.SquareProfile.cell_limit
#print axioms Collatz.SquareProfile.cell_limit

#check Collatz.SquareProfile.envelope_sum
#print axioms Collatz.SquareProfile.envelope_sum

#check Collatz.SquareProfile.prediction_sum
#print axioms Collatz.SquareProfile.prediction_sum

#check Collatz.SquareProfile.domination
#print axioms Collatz.SquareProfile.domination

#check Collatz.SquareProfile.error_sum
#print axioms Collatz.SquareProfile.error_sum

#check Collatz.SquareProfile.joint_limit
#print axioms Collatz.SquareProfile.joint_limit

#check Collatz.SquareProfile.high_profile
#print axioms Collatz.SquareProfile.high_profile

#check Collatz.SquareProfile.safe_profile
#print axioms Collatz.SquareProfile.safe_profile

#check Collatz.SquareProfile.total_limit
#print axioms Collatz.SquareProfile.total_limit

#check Collatz.SquareProfile.prediction_product
#print axioms Collatz.SquareProfile.prediction_product

#check Collatz.SquareProfile.prediction_total
#print axioms Collatz.SquareProfile.prediction_total

#check Collatz.SquareProfile.left_sum
#print axioms Collatz.SquareProfile.left_sum

#check Collatz.SquareProfile.left_support
#print axioms Collatz.SquareProfile.left_support

#check Collatz.SquareProfile.A₂_formula
#print axioms Collatz.SquareProfile.A₂_formula

#check Collatz.SquareProfile.A₂_pos
#print axioms Collatz.SquareProfile.A₂_pos

#check Collatz.SquareProfile.observed_total
#print axioms Collatz.SquareProfile.observed_total

#check Collatz.SquareProfile.endpoint_total
#print axioms Collatz.SquareProfile.endpoint_total

#check Collatz.SquareProfile.survival_total
#print axioms Collatz.SquareProfile.survival_total

#check Collatz.SquareProfile.gap_triangle
#print axioms Collatz.SquareProfile.gap_triangle

#check Collatz.SquareProfile.mass_gap
#print axioms Collatz.SquareProfile.mass_gap

#check Collatz.SquareProfile.norm_total
#print axioms Collatz.SquareProfile.norm_total

#check Collatz.SquareProfile.normalization_gap
#print axioms Collatz.SquareProfile.normalization_gap

#check Collatz.SquareProfile.first_gap
#print axioms Collatz.SquareProfile.first_gap

#check Collatz.SquareProfile.second_gap
#print axioms Collatz.SquareProfile.second_gap

#check Collatz.SquareProfile.tensor_left
#print axioms Collatz.SquareProfile.tensor_left

#check Collatz.SquareProfile.tensor_right
#print axioms Collatz.SquareProfile.tensor_right

#check Collatz.SquareProfile.independence_gap
#print axioms Collatz.SquareProfile.independence_gap

#check Collatz.SquareProfile.right_sum
#print axioms Collatz.SquareProfile.right_sum

#check Collatz.SquareProfile.right_lower
#print axioms Collatz.SquareProfile.right_lower

#check Collatz.SquareProfile.prediction_lower
#print axioms Collatz.SquareProfile.prediction_lower

#check Collatz.SquareProfile.norm_prediction
#print axioms Collatz.SquareProfile.norm_prediction

#check Collatz.SquareProfile.norm_observed
#print axioms Collatz.SquareProfile.norm_observed

#check Collatz.SquareProfile.probability_pos
#print axioms Collatz.SquareProfile.probability_pos

#check Collatz.SquareProfile.conditional_mass
#print axioms Collatz.SquareProfile.conditional_mass

#check Collatz.SquareProfile.conditional_limit
#print axioms Collatz.SquareProfile.conditional_limit

#check Collatz.SquareProfile.high_valuation
#print axioms Collatz.SquareProfile.high_valuation

#check Collatz.SquareProfile.safe_valuation
#print axioms Collatz.SquareProfile.safe_valuation

#check Collatz.SquareProfile.independence
#print axioms Collatz.SquareProfile.independence
