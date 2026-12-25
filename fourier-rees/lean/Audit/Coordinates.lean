module

import Collatz

/-!
# Coordinates — additional declarations

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

#check Collatz.Fourier.Sample.coefficient_norm
#print axioms Collatz.Fourier.Sample.coefficient_norm
#check Collatz.Fourier.Sample.coefficient_shift
#print axioms Collatz.Fourier.Sample.coefficient_shift
#check Collatz.Fourier.Sample.error_shift
#print axioms Collatz.Fourier.Sample.error_shift
#check Collatz.Fourier.Sample.expected_square
#print axioms Collatz.Fourier.Sample.expected_square
#check Collatz.Fourier.Sample.initial_error
#print axioms Collatz.Fourier.Sample.initial_error
#check Collatz.Fourier.Sample.mean_mono
#print axioms Collatz.Fourier.Sample.mean_mono
#check Collatz.Fourier.Sample.row_error
#print axioms Collatz.Fourier.Sample.row_error
#check Collatz.Fourier.Sample.square_error
#print axioms Collatz.Fourier.Sample.square_error
#check Collatz.Fourier.Sample.symmetrize
#print axioms Collatz.Fourier.Sample.symmetrize
#check Collatz.Fourier.Sample.transform_shift
#print axioms Collatz.Fourier.Sample.transform_shift
#check Collatz.Fourier.chord_lower
#print axioms Collatz.Fourier.chord_lower
#check Collatz.Fourier.far
#print axioms Collatz.Fourier.far
#check Collatz.Fourier.half_apply
#print axioms Collatz.Fourier.half_apply
#check Collatz.Fourier.half_away
#print axioms Collatz.Fourier.half_away
#check Collatz.Fourier.half_eq
#print axioms Collatz.Fourier.half_eq
#check Collatz.Fourier.half_norm
#print axioms Collatz.Fourier.half_norm
#check Collatz.Fourier.half_period
#print axioms Collatz.Fourier.half_period
#check Collatz.Fourier.in_interval
#print axioms Collatz.Fourier.in_interval
#check Collatz.Fourier.inner_le
#print axioms Collatz.Fourier.inner_le
#check Collatz.Fourier.inner_lower
#print axioms Collatz.Fourier.inner_lower
#check Collatz.Fourier.inside
#print axioms Collatz.Fourier.inside
#check Collatz.Fourier.ortho
#print axioms Collatz.Fourier.ortho
#check Collatz.Fourier.out_interval
#print axioms Collatz.Fourier.out_interval
#check Collatz.Fourier.outer_bound
#print axioms Collatz.Fourier.outer_bound
#check Collatz.Fourier.phase_shift
#print axioms Collatz.Fourier.phase_shift
#check Collatz.Fourier.product_bound
#print axioms Collatz.Fourier.product_bound
#check Collatz.Fourier.rate_pos
#print axioms Collatz.Fourier.rate_pos
#check Collatz.Fourier.reduce_phase
#print axioms Collatz.Fourier.reduce_phase
#check Collatz.Fourier.scaled_loss
#print axioms Collatz.Fourier.scaled_loss
#check Collatz.Fourier.series_geom
#print axioms Collatz.Fourier.series_geom
#check Collatz.Fourier.square
#print axioms Collatz.Fourier.square
#check Collatz.Fourier.tail
#print axioms Collatz.Fourier.tail
#check Collatz.Fourier.total
#print axioms Collatz.Fourier.total
#check Collatz.Fourier.total_square
#print axioms Collatz.Fourier.total_square
#check Collatz.GapLaw.Law.Valid
#print axioms Collatz.GapLaw.Law.Valid
#check Collatz.GapLaw.Law.weight
#print axioms Collatz.GapLaw.Law.weight
#check Collatz.GapLaw.bad_mass
#print axioms Collatz.GapLaw.bad_mass
#check Collatz.GapLaw.coding
#print axioms Collatz.GapLaw.coding
#check Collatz.GapLaw.coeff_bound
#print axioms Collatz.GapLaw.coeff_bound
#check Collatz.GapLaw.coeff_norm
#print axioms Collatz.GapLaw.coeff_norm
#check Collatz.GapLaw.error_sum
#print axioms Collatz.GapLaw.error_sum
#check Collatz.GapLaw.exceptional
#print axioms Collatz.GapLaw.exceptional
#check Collatz.GapLaw.exp_le
#print axioms Collatz.GapLaw.exp_le
#check Collatz.GapLaw.failures_injective
#print axioms Collatz.GapLaw.failures_injective
#check Collatz.GapLaw.fixed_prob
#print axioms Collatz.GapLaw.fixed_prob
#check Collatz.GapLaw.gaps
#print axioms Collatz.GapLaw.gaps
#check Collatz.GapLaw.half
#print axioms Collatz.GapLaw.half
#check Collatz.GapLaw.inverse
#print axioms Collatz.GapLaw.inverse
#check Collatz.GapLaw.local_bound
#print axioms Collatz.GapLaw.local_bound
#check Collatz.GapLaw.majorant
#print axioms Collatz.GapLaw.majorant
#check Collatz.GapLaw.margin_exists
#print axioms Collatz.GapLaw.margin_exists
#check Collatz.GapLaw.mixture
#print axioms Collatz.GapLaw.mixture
#check Collatz.GapLaw.product
#print axioms Collatz.GapLaw.product
#check Collatz.GapLaw.read_encode
#print axioms Collatz.GapLaw.read_encode
#check Collatz.GapLaw.sum_failures
#print axioms Collatz.GapLaw.sum_failures
#check Collatz.GapLaw.value_bounds
#print axioms Collatz.GapLaw.value_bounds
#check Collatz.GapLaw.value_sum
#print axioms Collatz.GapLaw.value_sum
#check Collatz.GapLaw.weight_sum
#print axioms Collatz.GapLaw.weight_sum
#check Collatz.Matching.Fibres.Cell
#print axioms Collatz.Matching.Fibres.Cell
#check Collatz.Matching.Fibres.Stable
#print axioms Collatz.Matching.Fibres.Stable
#check Collatz.Matching.Fibres.average
#print axioms Collatz.Matching.Fibres.average
#check Collatz.Matching.Fibres.averaged
#print axioms Collatz.Matching.Fibres.averaged
#check Collatz.Matching.Fibres.averaged_turn
#print axioms Collatz.Matching.Fibres.averaged_turn
#check Collatz.Matching.Fibres.block
#print axioms Collatz.Matching.Fibres.block
#check Collatz.Matching.Fibres.covers
#print axioms Collatz.Matching.Fibres.covers
#check Collatz.Matching.Fibres.digit
#print axioms Collatz.Matching.Fibres.digit
#check Collatz.Matching.Fibres.has_word
#print axioms Collatz.Matching.Fibres.has_word
#check Collatz.Matching.Fibres.law
#print axioms Collatz.Matching.Fibres.law
#check Collatz.Matching.Fibres.mass
#print axioms Collatz.Matching.Fibres.mass
#check Collatz.Matching.Fibres.mass_nonneg
#print axioms Collatz.Matching.Fibres.mass_nonneg
#check Collatz.Matching.Fibres.mass_one
#print axioms Collatz.Matching.Fibres.mass_one
#check Collatz.Matching.Fibres.mem
#print axioms Collatz.Matching.Fibres.mem
#check Collatz.Matching.Fibres.on_cell
#print axioms Collatz.Matching.Fibres.on_cell
#check Collatz.Matching.Fibres.pair_choice
#print axioms Collatz.Matching.Fibres.pair_choice
#check Collatz.Matching.Fibres.restricted
#print axioms Collatz.Matching.Fibres.restricted
#check Collatz.Matching.Fibres.symmetric
#print axioms Collatz.Matching.Fibres.symmetric
#check Collatz.Matching.Fibres.turn_weight
#print axioms Collatz.Matching.Fibres.turn_weight
#check Collatz.Matching.Fibres.weight
#print axioms Collatz.Matching.Fibres.weight
#check Collatz.Matching.Formula.bound
#print axioms Collatz.Matching.Formula.bound
#check Collatz.Matching.Formula.change_eq
#print axioms Collatz.Matching.Formula.change_eq
#check Collatz.Matching.Formula.independent
#print axioms Collatz.Matching.Formula.independent
#check Collatz.Matching.Formula.selected
#print axioms Collatz.Matching.Formula.selected
#check Collatz.Matching.Formula.successful
#print axioms Collatz.Matching.Formula.successful
#check Collatz.Matching.Multiple.decompose
#print axioms Collatz.Matching.Multiple.decompose
#check Collatz.Matching.band_error
#print axioms Collatz.Matching.band_error
#check Collatz.Matching.branch_lt
#print axioms Collatz.Matching.branch_lt
#check Collatz.Matching.branch_unique
#print axioms Collatz.Matching.branch_unique
#check Collatz.Matching.brief_forward
#print axioms Collatz.Matching.brief_forward
#check Collatz.Matching.cardinal
#print axioms Collatz.Matching.cardinal
#check Collatz.Matching.change_turn
#print axioms Collatz.Matching.change_turn
#check Collatz.Matching.first
#print axioms Collatz.Matching.first
#check Collatz.Matching.forward_swap
#print axioms Collatz.Matching.forward_swap
#check Collatz.Matching.freq_lattice
#print axioms Collatz.Matching.freq_lattice
#check Collatz.Matching.in_band
#print axioms Collatz.Matching.in_band
#check Collatz.Matching.kept
#print axioms Collatz.Matching.kept
#check Collatz.Matching.left_bound
#print axioms Collatz.Matching.left_bound
#check Collatz.Matching.moved_rank
#print axioms Collatz.Matching.moved_rank
#check Collatz.Matching.not_zero
#print axioms Collatz.Matching.not_zero
#check Collatz.Matching.occurs
#print axioms Collatz.Matching.occurs
#check Collatz.Matching.odd_test
#print axioms Collatz.Matching.odd_test
#check Collatz.Matching.position
#print axioms Collatz.Matching.position
#check Collatz.Matching.rank_at
#print axioms Collatz.Matching.rank_at
#check Collatz.Matching.rank_mem
#print axioms Collatz.Matching.rank_mem
#check Collatz.Matching.rank_turn
#print axioms Collatz.Matching.rank_turn
#check Collatz.Matching.raw_direct
#print axioms Collatz.Matching.raw_direct
#check Collatz.Matching.raw_forward
#print axioms Collatz.Matching.raw_forward
#check Collatz.Matching.raw_success
#print axioms Collatz.Matching.raw_success
#check Collatz.Matching.right_bound
#print axioms Collatz.Matching.right_bound
#check Collatz.Matching.symmetry
#print axioms Collatz.Matching.symmetry
#check Collatz.Matching.terminal
#print axioms Collatz.Matching.terminal
#check Collatz.Matching.triangle_size
#print axioms Collatz.Matching.triangle_size
#check Collatz.Matching.turn_fixed
#print axioms Collatz.Matching.turn_fixed
#check Collatz.Matching.unmoved
#print axioms Collatz.Matching.unmoved
#check Collatz.Precision.Fits.binary
#print axioms Collatz.Precision.Fits.binary
#check Collatz.Precision.Fits.modulus
#print axioms Collatz.Precision.Fits.modulus
#check Collatz.Precision.Fits.mono
#print axioms Collatz.Precision.Fits.mono
#check Collatz.Precision.Fits.noBinary
#print axioms Collatz.Precision.Fits.noBinary
#check Collatz.Precision.JointWindow.actualTest
#print axioms Collatz.Precision.JointWindow.actualTest
#check Collatz.Precision.JointWindow.code_event
#print axioms Collatz.Precision.JointWindow.code_event
#check Collatz.Precision.JointWindow.costs
#print axioms Collatz.Precision.JointWindow.costs
#check Collatz.Precision.JointWindow.given
#print axioms Collatz.Precision.JointWindow.given
#check Collatz.Precision.JointWindow.given_eq
#print axioms Collatz.Precision.JointWindow.given_eq
#check Collatz.Precision.JointWindow.lift_value
#print axioms Collatz.Precision.JointWindow.lift_value
#check Collatz.Precision.JointWindow.normal
#print axioms Collatz.Precision.JointWindow.normal
#check Collatz.Precision.JointWindow.oddCode
#print axioms Collatz.Precision.JointWindow.oddCode
#check Collatz.Precision.JointWindow.offset
#print axioms Collatz.Precision.JointWindow.offset
#check Collatz.Precision.JointWindow.splitK
#print axioms Collatz.Precision.JointWindow.splitK
#check Collatz.Precision.JointWindow.test
#print axioms Collatz.Precision.JointWindow.test
#check Collatz.Precision.Limits.Cap
#print axioms Collatz.Precision.Limits.Cap
#check Collatz.Precision.Limits.OnBand
#print axioms Collatz.Precision.Limits.OnBand
#check Collatz.Precision.Limits.actual_lt
#print axioms Collatz.Precision.Limits.actual_lt
#check Collatz.Precision.Limits.atom_sum
#print axioms Collatz.Precision.Limits.atom_sum
#check Collatz.Precision.Limits.cell
#print axioms Collatz.Precision.Limits.cell
#check Collatz.Precision.Limits.necessary
#print axioms Collatz.Precision.Limits.necessary
#check Collatz.Precision.Limits.raw_lt
#print axioms Collatz.Precision.Limits.raw_lt
#check Collatz.Precision.Ready.actual_pair
#print axioms Collatz.Precision.Ready.actual_pair
#check Collatz.Precision.Ready.average
#print axioms Collatz.Precision.Ready.average
#check Collatz.Precision.Ready.box
#print axioms Collatz.Precision.Ready.box
#check Collatz.Precision.Ready.displacement
#print axioms Collatz.Precision.Ready.displacement
#check Collatz.Precision.Ready.grid_cost
#print axioms Collatz.Precision.Ready.grid_cost
#check Collatz.Precision.Ready.interval
#print axioms Collatz.Precision.Ready.interval
#check Collatz.Precision.Ready.loss_of_width
#print axioms Collatz.Precision.Ready.loss_of_width
#check Collatz.Precision.Ready.on_line
#print axioms Collatz.Precision.Ready.on_line
#check Collatz.Precision.Ready.pair
#print axioms Collatz.Precision.Ready.pair
#check Collatz.Precision.absolute_sum
#print axioms Collatz.Precision.absolute_sum
#check Collatz.Precision.all_lengths
#print axioms Collatz.Precision.all_lengths
#check Collatz.Precision.by_class
#print axioms Collatz.Precision.by_class
#check Collatz.Precision.class_sum
#print axioms Collatz.Precision.class_sum
#check Collatz.Precision.conditional_law
#print axioms Collatz.Precision.conditional_law
#check Collatz.Precision.conditional_sum
#print axioms Collatz.Precision.conditional_sum
#check Collatz.Precision.cube
#print axioms Collatz.Precision.cube
#check Collatz.Precision.denominator
#print axioms Collatz.Precision.denominator
#check Collatz.Precision.displacement_decay
#print axioms Collatz.Precision.displacement_decay
#check Collatz.Precision.end_is_odd
#print axioms Collatz.Precision.end_is_odd
#check Collatz.Precision.endpoint_empty
#print axioms Collatz.Precision.endpoint_empty
#check Collatz.Precision.endpoint_sum
#print axioms Collatz.Precision.endpoint_sum
#check Collatz.Precision.fits_binary
#print axioms Collatz.Precision.fits_binary
#check Collatz.Precision.fits_iff
#print axioms Collatz.Precision.fits_iff
#check Collatz.Precision.indicator_end
#print axioms Collatz.Precision.indicator_end
#check Collatz.Precision.initial_event
#print axioms Collatz.Precision.initial_event
#check Collatz.Precision.intervals
#print axioms Collatz.Precision.intervals
#check Collatz.Precision.make_small
#print axioms Collatz.Precision.make_small
#check Collatz.Precision.odd
#print axioms Collatz.Precision.odd
#check Collatz.Precision.pairs
#print axioms Collatz.Precision.pairs
#check Collatz.Precision.positive_mono
#print axioms Collatz.Precision.positive_mono
#check Collatz.Precision.prob_all
#print axioms Collatz.Precision.prob_all
#check Collatz.Precision.rawRate_pos
#print axioms Collatz.Precision.rawRate_pos
#check Collatz.Precision.raw_transfer
#print axioms Collatz.Precision.raw_transfer
#check Collatz.Precision.rees_four_one
#print axioms Collatz.Precision.rees_four_one
#check Collatz.Precision.rees_one
#print axioms Collatz.Precision.rees_one
#check Collatz.Precision.rees_residue
#print axioms Collatz.Precision.rees_residue
#check Collatz.Precision.rees_test
#print axioms Collatz.Precision.rees_test
#check Collatz.Precision.relative_ratio
#print axioms Collatz.Precision.relative_ratio
#check Collatz.Precision.restrict_bits
#print axioms Collatz.Precision.restrict_bits
#check Collatz.Precision.smoothing_decay
#print axioms Collatz.Precision.smoothing_decay
#check Collatz.Precision.unreduced
#print axioms Collatz.Precision.unreduced
#check Collatz.Rees.Schedule.B_bound
#print axioms Collatz.Rees.Schedule.B_bound
#check Collatz.Rees.Schedule.Follows.affine
#print axioms Collatz.Rees.Schedule.Follows.affine
#check Collatz.Rees.Schedule.Follows.end_lt
#print axioms Collatz.Rees.Schedule.Follows.end_lt
#check Collatz.Rees.Schedule.Follows.gap_value
#print axioms Collatz.Rees.Schedule.Follows.gap_value
#check Collatz.Rees.Schedule.Follows.lift
#print axioms Collatz.Rees.Schedule.Follows.lift
#check Collatz.Rees.Schedule.Follows.starts_odd
#print axioms Collatz.Rees.Schedule.Follows.starts_odd
#check Collatz.Rees.Schedule.Swap.bounded_success
#print axioms Collatz.Rees.Schedule.Swap.bounded_success
#check Collatz.Rees.Schedule.Swap.nonintegral
#print axioms Collatz.Rees.Schedule.Swap.nonintegral
#check Collatz.Rees.Schedule.Swap.success
#print axioms Collatz.Rees.Schedule.Swap.success
#check Collatz.Rees.Schedule.Swap.translate
#print axioms Collatz.Rees.Schedule.Swap.translate
#check Collatz.Rees.Schedule.X_box
#print axioms Collatz.Rees.Schedule.X_box
#check Collatz.Rees.Schedule.X_mem
#print axioms Collatz.Rees.Schedule.X_mem
#check Collatz.Rees.Schedule.Y_box
#print axioms Collatz.Rees.Schedule.Y_box
#check Collatz.Rees.Schedule.Y_mem
#print axioms Collatz.Rees.Schedule.Y_mem
#check Collatz.Rees.Schedule.canonical_end
#print axioms Collatz.Rees.Schedule.canonical_end
#check Collatz.Rees.Schedule.center_lt
#print axioms Collatz.Rees.Schedule.center_lt
#check Collatz.Rees.Schedule.disjoint
#print axioms Collatz.Rees.Schedule.disjoint
#check Collatz.Rees.Schedule.enlarged_pair
#print axioms Collatz.Rees.Schedule.enlarged_pair
#check Collatz.Rees.Schedule.exists_start
#print axioms Collatz.Rees.Schedule.exists_start
#check Collatz.Rees.Schedule.follows_iff
#print axioms Collatz.Rees.Schedule.follows_iff
#check Collatz.Rees.Schedule.initial_lt
#print axioms Collatz.Rees.Schedule.initial_lt
#check Collatz.Rees.Schedule.n_follows
#print axioms Collatz.Rees.Schedule.n_follows
#check Collatz.Rees.Schedule.n_lt
#print axioms Collatz.Rees.Schedule.n_lt
#check Collatz.Rees.Schedule.ofGaps_gap
#print axioms Collatz.Rees.Schedule.ofGaps_gap
#check Collatz.Rees.Schedule.ofGaps_start
#print axioms Collatz.Rees.Schedule.ofGaps_start
#check Collatz.Rees.Schedule.phase_shift
#print axioms Collatz.Rees.Schedule.phase_shift
#check Collatz.Rees.Schedule.preimages
#print axioms Collatz.Rees.Schedule.preimages
#check Collatz.Rees.Schedule.prescribed_iff
#print axioms Collatz.Rees.Schedule.prescribed_iff
#check Collatz.Rees.Schedule.prescribed_lift
#print axioms Collatz.Rees.Schedule.prescribed_lift
#check Collatz.Rees.Schedule.raw_digits
#print axioms Collatz.Rees.Schedule.raw_digits
#check Collatz.Rees.Schedule.realizes
#print axioms Collatz.Rees.Schedule.realizes
#check Collatz.Rees.Schedule.residue
#print axioms Collatz.Rees.Schedule.residue
#check Collatz.Rees.Schedule.shift_swap
#print axioms Collatz.Rees.Schedule.shift_swap
#check Collatz.Rees.Schedule.source_eq
#print axioms Collatz.Rees.Schedule.source_eq
#check Collatz.Rees.Schedule.source_lt
#print axioms Collatz.Rees.Schedule.source_lt
#check Collatz.Rees.Schedule.source_unique
#print axioms Collatz.Rees.Schedule.source_unique
#check Collatz.Rees.Schedule.target_eq
#print axioms Collatz.Rees.Schedule.target_eq
#check Collatz.Rees.Schedule.target_lt
#print axioms Collatz.Rees.Schedule.target_lt
#check Collatz.Rees.Schedule.target_unique
#print axioms Collatz.Rees.Schedule.target_unique
#check Collatz.Rees.Schedule.translate
#print axioms Collatz.Rees.Schedule.translate
#check Collatz.Rees.Schedule.u_lt
#print axioms Collatz.Rees.Schedule.u_lt
#check Collatz.Rees.Side.displacement
#print axioms Collatz.Rees.Side.displacement
#check Collatz.Rees.Side.unwrap
#print axioms Collatz.Rees.Side.unwrap
#check Collatz.Rees.Side.within
#print axioms Collatz.Rees.Side.within
#check Collatz.Rees.box_exists
#print axioms Collatz.Rees.box_exists
#check Collatz.Rees.box_slice
#print axioms Collatz.Rees.box_slice
#check Collatz.Rees.cut
#print axioms Collatz.Rees.cut
#check Collatz.Rees.digit_lt
#print axioms Collatz.Rees.digit_lt
#check Collatz.Rees.double_residue
#print axioms Collatz.Rees.double_residue
#check Collatz.Rees.even_exact
#print axioms Collatz.Rees.even_exact
#check Collatz.Rees.forward_back
#print axioms Collatz.Rees.forward_back
#check Collatz.Rees.index_eq
#print axioms Collatz.Rees.index_eq
#check Collatz.Rees.initial_digits
#print axioms Collatz.Rees.initial_digits
#check Collatz.Rees.odd_bound
#print axioms Collatz.Rees.odd_bound
#check Collatz.Rees.odd_projection
#print axioms Collatz.Rees.odd_projection
#check Collatz.Rees.part_of_box
#print axioms Collatz.Rees.part_of_box
#check Collatz.Rees.period
#print axioms Collatz.Rees.period
#check Collatz.Rees.phase_period
#print axioms Collatz.Rees.phase_period
#check Collatz.Rees.real_bound
#print axioms Collatz.Rees.real_bound
#check Collatz.Rees.residue_index
#print axioms Collatz.Rees.residue_index
#check Collatz.Rees.slice_bound
#print axioms Collatz.Rees.slice_bound
#check Collatz.Rees.translated
#print axioms Collatz.Rees.translated
#check Collatz.Rees.w_lt
#print axioms Collatz.Rees.w_lt
#check Collatz.Rees.w_mod
#print axioms Collatz.Rees.w_mod
#check Collatz.Rees.whole_iff
#print axioms Collatz.Rees.whole_iff
#check Collatz.Rees.z_lt
#print axioms Collatz.Rees.z_lt
#check Collatz.Rees.z_mod
#print axioms Collatz.Rees.z_mod
#check Collatz.Rees.z_truncate
#print axioms Collatz.Rees.z_truncate
