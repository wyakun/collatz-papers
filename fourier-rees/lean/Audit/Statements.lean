module

import Collatz

/-!
# Supporting estimates in the order of the paper

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

-- 2.1  lem:coordinates  Three pairs
#check Collatz.Rees.unit
#print axioms Collatz.Rees.unit
#check Collatz.Rees.block_identity
#print axioms Collatz.Rees.block_identity
#check Collatz.Rees.Schedule.raw_pair
#print axioms Collatz.Rees.Schedule.raw_pair
#check Collatz.Rees.Schedule.digit_residue
#print axioms Collatz.Rees.Schedule.digit_residue
#check Collatz.Rees.Schedule.canonical_pair
#print axioms Collatz.Rees.Schedule.canonical_pair
#check Collatz.Rees.Schedule.Z_lift
#print axioms Collatz.Rees.Schedule.Z_lift
#check Collatz.Rees.Schedule.W_lift
#print axioms Collatz.Rees.Schedule.W_lift
#check Collatz.Rees.Schedule.carry_lt
#print axioms Collatz.Rees.Schedule.carry_lt
#check Collatz.Rees.Schedule.prescribed_class
#print axioms Collatz.Rees.Schedule.prescribed_class
#check Collatz.Rees.Schedule.actual_pair
#print axioms Collatz.Rees.Schedule.actual_pair
#check Collatz.Rees.sample_values
#print axioms Collatz.Rees.sample_values
#check Collatz.Rees.sample_orbit
#print axioms Collatz.Rees.sample_orbit
#check Collatz.parity_bijective
#print axioms Collatz.parity_bijective
#check Collatz.Precision.Geometric.Realizes
#print axioms Collatz.Precision.Geometric.Realizes
#check Collatz.Precision.Geometric.least_start
#print axioms Collatz.Precision.Geometric.least_start

-- 2.2  lem:circle  Enlarging both moduli
#check Collatz.Rees.Schedule.B_small
#print axioms Collatz.Rees.Schedule.B_small
#check Collatz.Rees.Schedule.center_iff
#print axioms Collatz.Rees.Schedule.center_iff
#check Collatz.Rees.Schedule.X_eq
#print axioms Collatz.Rees.Schedule.X_eq
#check Collatz.Rees.Schedule.Y_eq
#print axioms Collatz.Rees.Schedule.Y_eq
#check Collatz.Rees.Schedule.X_shift
#print axioms Collatz.Rees.Schedule.X_shift
#check Collatz.Rees.Schedule.Y_shift
#print axioms Collatz.Rees.Schedule.Y_shift
#check Collatz.Rees.Schedule.difference
#print axioms Collatz.Rees.Schedule.difference
#check Collatz.Rees.Schedule.compare
#print axioms Collatz.Rees.Schedule.compare

-- 2.3  lem:phases  Two exchange phases
#check Collatz.Rees.Schedule.Swap.change_B
#print axioms Collatz.Rees.Schedule.Swap.change_B
#check Collatz.Rees.Schedule.Swap.shift
#print axioms Collatz.Rees.Schedule.Swap.shift
#check Collatz.Rees.Schedule.Swap.phases
#print axioms Collatz.Rees.Schedule.Swap.phases
#check Collatz.Matching.formulaY
#print axioms Collatz.Matching.formulaY
#check Collatz.Matching.formulaX
#print axioms Collatz.Matching.formulaX

-- 2.5  lem:orient  Averaging orientations
#check Collatz.Matching.Fibres.observed
#print axioms Collatz.Matching.Fibres.observed
#check Collatz.Matching.Fibres.observed_stable
#print axioms Collatz.Matching.Fibres.observed_stable
#check Collatz.Matching.Fibres.agree
#print axioms Collatz.Matching.Fibres.agree
#check Collatz.Matching.Fibres.Invariant
#print axioms Collatz.Matching.Fibres.Invariant
#check Collatz.Matching.Fibres.of_formula
#print axioms Collatz.Matching.Fibres.of_formula
#check Collatz.Matching.Fibres.conditional_value
#print axioms Collatz.Matching.Fibres.conditional_value
#check Collatz.Matching.Fibres.cosine_product
#print axioms Collatz.Matching.Fibres.cosine_product
#check Collatz.Matching.Fibres.conditional_bound
#print axioms Collatz.Matching.Fibres.conditional_bound
#check Collatz.Matching.Fibres.single
#print axioms Collatz.Matching.Fibres.single
#check Collatz.Fourier.Sample.orbit_average
#print axioms Collatz.Fourier.Sample.orbit_average
#check Collatz.Fourier.Sample.cancel
#print axioms Collatz.Fourier.Sample.cancel

-- 2.6  lem:smooth  Discrete smoothing
#check Collatz.Fourier.Sample.kernel_error
#print axioms Collatz.Fourier.Sample.kernel_error
#check Collatz.Fourier.Sample.majorant
#print axioms Collatz.Fourier.Sample.majorant
#check Collatz.Fourier.Sample.minorant
#print axioms Collatz.Fourier.Sample.minorant
#check Collatz.Fourier.Sample.discrepancy
#print axioms Collatz.Fourier.Sample.discrepancy
#check Collatz.Fourier.Sample.interval_bound
#print axioms Collatz.Fourier.Sample.interval_bound
#check Collatz.Fourier.Sample.translated
#print axioms Collatz.Fourier.Sample.translated

-- 2.7  prop:tests  Fixed-total tests
#check Collatz.Rees.canonical_bound
#print axioms Collatz.Rees.canonical_bound
#check Collatz.Rees.actual_bound
#print axioms Collatz.Rees.actual_bound
#check Collatz.Precision.JointWindow.slice
#print axioms Collatz.Precision.JointWindow.slice
#check Collatz.Precision.JointWindow.lift_event
#print axioms Collatz.Precision.JointWindow.lift_event
#check Collatz.Rees.raw_real_bound
#print axioms Collatz.Rees.raw_real_bound

-- 2.8  cor:canonical  Canonical and actual coordinates
#check Collatz.Precision.shrink
#print axioms Collatz.Precision.shrink
#check Collatz.Precision.available
#print axioms Collatz.Precision.available
#check Collatz.Precision.Ready.canonical
#print axioms Collatz.Precision.Ready.canonical
#check Collatz.Precision.Ready.actual
#print axioms Collatz.Precision.Ready.actual
#check Collatz.Precision.Ready.odd
#print axioms Collatz.Precision.Ready.odd
#check Collatz.Precision.Ready.real_test
#print axioms Collatz.Precision.Ready.real_test
#check Collatz.Precision.Ready.unreduced
#print axioms Collatz.Precision.Ready.unreduced
#check Collatz.Precision.JointWindow.fixed
#print axioms Collatz.Precision.JointWindow.fixed

-- 3.1  lem:radius  Encoding by a sum
#check Collatz.Watch.total_bound
#print axioms Collatz.Watch.total_bound
#check Collatz.Watch.tag_carries
#print axioms Collatz.Watch.tag_carries
#check Collatz.Watch.label_card
#print axioms Collatz.Watch.label_card
#check Collatz.Watch.kraft
#print axioms Collatz.Watch.kraft
#check Collatz.Watch.pack
#print axioms Collatz.Watch.pack
#check Collatz.Watch.late
#print axioms Collatz.Watch.late
#check Collatz.Watch.coding
#print axioms Collatz.Watch.coding

-- 3.2  lem:renewal  Restarting on fresh letters
#check Collatz.Watch.restart
#print axioms Collatz.Watch.restart
#check Collatz.Watch.compare_first
#print axioms Collatz.Watch.compare_first
#check Collatz.Watch.compare_whole
#print axioms Collatz.Watch.compare_whole
#check Collatz.Watch.iterate
#print axioms Collatz.Watch.iterate
#check Collatz.Watch.restart_bound
#print axioms Collatz.Watch.restart_bound

-- 3.3  prop:single  A single observation suffices
#check Collatz.Watch.Decay.moment
#print axioms Collatz.Watch.Decay.moment
#check Collatz.Watch.InitialBound.shrink
#print axioms Collatz.Watch.InitialBound.shrink
#check Collatz.Watch.strict_factor
#print axioms Collatz.Watch.strict_factor
#check Collatz.Watch.single
#print axioms Collatz.Watch.single
#check Collatz.Watch.compact
#print axioms Collatz.Watch.compact
#check Collatz.Exchange.Code
#print axioms Collatz.Exchange.Code

-- 4.1  lem:digits  Fresh digits
#check Collatz.Digits.flip
#print axioms Collatz.Digits.flip
#check Collatz.Digits.paired
#print axioms Collatz.Digits.paired
#check Collatz.Digits.period_exceptions
#print axioms Collatz.Digits.period_exceptions
#check Collatz.Digits.fresh_digits
#print axioms Collatz.Digits.fresh_digits
#check Collatz.BinaryExit.low_power
#print axioms Collatz.BinaryExit.low_power

-- 4.2  lem:periodic  Translation under a binomial law
#check Collatz.BinaryExit.atom_bound
#print axioms Collatz.BinaryExit.atom_bound
#check Collatz.BinaryExit.advance_many
#print axioms Collatz.BinaryExit.advance_many
#check Collatz.BinaryExit.periodic_test
#print axioms Collatz.BinaryExit.periodic_test
#check Collatz.BinaryExit.fresh
#print axioms Collatz.BinaryExit.fresh

-- 4.3  lem:digitloss  Digit loss on the grid
#check Collatz.BinaryExit.Break.unique
#print axioms Collatz.BinaryExit.Break.unique
#check Collatz.BinaryExit.real_query
#print axioms Collatz.BinaryExit.real_query
#check Collatz.BinaryExit.white_of_hit
#print axioms Collatz.BinaryExit.white_of_hit
#check Collatz.BinaryExit.hits_bound
#print axioms Collatz.BinaryExit.hits_bound
#check Collatz.BinaryExit.near_mean
#print axioms Collatz.BinaryExit.near_mean
#check Collatz.BinaryExit.pointwise
#print axioms Collatz.BinaryExit.pointwise
#check Collatz.BinaryExit.dim_bound
#print axioms Collatz.BinaryExit.dim_bound
#check Collatz.BinaryExit.dim_bound_fixed
#print axioms Collatz.BinaryExit.dim_bound_fixed

-- 4.4  lem:long  A long binary exit
#check Collatz.BinaryExit.scale_sd
#print axioms Collatz.BinaryExit.scale_sd
#check Collatz.BinaryExit.loss_bound
#print axioms Collatz.BinaryExit.loss_bound
#check Collatz.BinaryExit.dim_decay
#print axioms Collatz.BinaryExit.dim_decay
#check Collatz.BinaryExit.sparse_decay
#print axioms Collatz.BinaryExit.sparse_decay
#check Collatz.BinaryExit.dim_decay_fixed
#print axioms Collatz.BinaryExit.dim_decay_fixed
#check Collatz.BinaryExit.sparse_decay_fixed
#print axioms Collatz.BinaryExit.sparse_decay_fixed

-- 4.5  prop:binary  The divisibility branch
#check Collatz.BinaryExit.at_cut
#print axioms Collatz.BinaryExit.at_cut
#check Collatz.BinaryExit.loss_point
#print axioms Collatz.BinaryExit.loss_point
#check Collatz.BinaryExit.lost_bound
#print axioms Collatz.BinaryExit.lost_bound
#check Collatz.BinaryExit.binary
#print axioms Collatz.BinaryExit.binary
#check Collatz.BinaryExit.split_observation
#print axioms Collatz.BinaryExit.split_observation

-- 4.6  lem:barriers  Two barrier bounds
#check Collatz.Barrier.energy_identity
#print axioms Collatz.Barrier.energy_identity
#check Collatz.Barrier.energy_drop
#print axioms Collatz.Barrier.energy_drop
#check Collatz.Barrier.envelope_bound
#print axioms Collatz.Barrier.envelope_bound
#check Collatz.Barrier.survival
#print axioms Collatz.Barrier.survival
#check Collatz.Barrier.maximum
#print axioms Collatz.Barrier.maximum
#check Collatz.Barrier.pair_variance
#print axioms Collatz.Barrier.pair_variance
#check Collatz.Barrier.barriers
#print axioms Collatz.Barrier.barriers

-- 4.7  lem:atoms  Exit atoms
#check Collatz.Barrier.reverse_positive
#print axioms Collatz.Barrier.reverse_positive
#check Collatz.Barrier.cut_probability
#print axioms Collatz.Barrier.cut_probability
#check Collatz.Barrier.first_crossing
#print axioms Collatz.Barrier.first_crossing
#check Collatz.Barrier.uniform_atom
#print axioms Collatz.Barrier.uniform_atom
#check Collatz.Barrier.candidate_of_crossing
#print axioms Collatz.Barrier.candidate_of_crossing

-- 4.8  lem:realgrid  Real crossing on the grid
#check Collatz.RealGrid.Lift.formula
#print axioms Collatz.RealGrid.Lift.formula
#check Collatz.RealGrid.Lift.away
#print axioms Collatz.RealGrid.Lift.away
#check Collatz.RealGrid.Exit.nonzero
#print axioms Collatz.RealGrid.Exit.nonzero
#check Collatz.RealGrid.Exit.above
#print axioms Collatz.RealGrid.Exit.above
#check Collatz.RealGrid.Exit.below
#print axioms Collatz.RealGrid.Exit.below
#check Collatz.RealGrid.Exit.event
#print axioms Collatz.RealGrid.Exit.event
#check Collatz.RealGrid.Exit.overshoot
#print axioms Collatz.RealGrid.Exit.overshoot
#check Collatz.RealGrid.Exit.later
#print axioms Collatz.RealGrid.Exit.later
#check Collatz.RealGrid.Exit.covers
#print axioms Collatz.RealGrid.Exit.covers
#check Collatz.RealGrid.Exit.color
#print axioms Collatz.RealGrid.Exit.color

-- 4.9  lem:marked  A finite cover from rounded multiples
#check Collatz.RealMarks.slip_bound
#print axioms Collatz.RealMarks.slip_bound
#check Collatz.RealMarks.slip_free
#print axioms Collatz.RealMarks.slip_free
#check Collatz.RealMarks.mass
#print axioms Collatz.RealMarks.mass
#check Collatz.RealMarks.short_bound
#print axioms Collatz.RealMarks.short_bound
#check Collatz.RealMarks.Schedule.in_short
#print axioms Collatz.RealMarks.Schedule.in_short
#check Collatz.RealMarks.Schedule.recover
#print axioms Collatz.RealMarks.Schedule.recover
#check Collatz.RealMarks.Schedule.close
#print axioms Collatz.RealMarks.Schedule.close
#check Collatz.RealMarks.Schedule.cover
#print axioms Collatz.RealMarks.Schedule.cover

-- 4.10  lem:markedmass  Mass of the marked candidates
#check Collatz.MarkSpacing.Good.amp_distance
#print axioms Collatz.MarkSpacing.Good.amp_distance
#check Collatz.MarkSpacing.Good.separation
#print axioms Collatz.MarkSpacing.Good.separation
#check Collatz.MarkSpacing.Good.span
#print axioms Collatz.MarkSpacing.Good.span
#check Collatz.MarkSpacing.interval_count
#print axioms Collatz.MarkSpacing.interval_count
#check Collatz.MarkSpacing.interval_mass
#print axioms Collatz.MarkSpacing.interval_mass
#check Collatz.MarkSpacing.atom
#print axioms Collatz.MarkSpacing.atom
#check Collatz.MarkSpacing.estimate
#print axioms Collatz.MarkSpacing.estimate
#check Collatz.Separation.External.bls_threshold
#print axioms Collatz.Separation.External.bls_threshold

-- 4.11  prop:real  The real branch
#check Collatz.RealWindow.independent
#print axioms Collatz.RealWindow.independent
#check Collatz.RealWindow.hit_sum
#print axioms Collatz.RealWindow.hit_sum
#check Collatz.RealWindow.total_mean
#print axioms Collatz.RealWindow.total_mean
#check Collatz.RealDecay.shock_mean
#print axioms Collatz.RealDecay.shock_mean
#check Collatz.RealDecay.real_estimate
#print axioms Collatz.RealDecay.real_estimate
#check Collatz.RealDecay.majorize
#print axioms Collatz.RealDecay.majorize
#check Collatz.RealDecay.realCut
#print axioms Collatz.RealDecay.realCut
#check Collatz.RealDecay.covered
#print axioms Collatz.RealDecay.covered
#check Collatz.RealWindow.entry_mean
#print axioms Collatz.RealWindow.entry_mean
#check Collatz.RealWindow.one_future
#print axioms Collatz.RealWindow.one_future

-- 4.12  cor:compact  Compact costs on the right
#check Collatz.BinaryExit.observation
#print axioms Collatz.BinaryExit.observation
#check Collatz.RealDecay.realCut
#print axioms Collatz.RealDecay.realCut
#check Collatz.RealDecay.first_observation
#print axioms Collatz.RealDecay.first_observation
#check Collatz.RealDecay.records
#print axioms Collatz.RealDecay.records
#check Collatz.MarkSpacing.from_bls
#print axioms Collatz.MarkSpacing.from_bls
#check Collatz.Watch.single
#print axioms Collatz.Watch.single

-- 5.1  lem:neighbor  A common exit numerator
#check Collatz.SparseBlocks.Dark.constant
#print axioms Collatz.SparseBlocks.Dark.constant
#check Collatz.SparseBlocks.Trigger.neighbor
#print axioms Collatz.SparseBlocks.Trigger.neighbor
#check Collatz.SparseBlocks.Trigger.same_time
#print axioms Collatz.SparseBlocks.Trigger.same_time
#check Collatz.SparseBlocks.common_num
#print axioms Collatz.SparseBlocks.common_num
#check Collatz.SparseBlocks.neighbors
#print axioms Collatz.SparseBlocks.neighbors
#check Collatz.SparseBlocks.local_count
#print axioms Collatz.SparseBlocks.local_count

-- 5.2  lem:change  Comparison of totals
#check Collatz.NearbyTotals.Room.neighbors
#print axioms Collatz.NearbyTotals.Room.neighbors
#check Collatz.NearbyTotals.rows
#print axioms Collatz.NearbyTotals.rows
#check Collatz.NearbyTotals.columns
#print axioms Collatz.NearbyTotals.columns
#check Collatz.NearbyTotals.compare
#print axioms Collatz.NearbyTotals.compare
#check Collatz.NearbyTotals.probability
#print axioms Collatz.NearbyTotals.probability
#check Collatz.NearbyTotals.moment
#print axioms Collatz.NearbyTotals.moment

-- 5.3  lem:sliding  A sliding count
#check Collatz.Sliding.Rare.card
#print axioms Collatz.Sliding.Rare.card
#check Collatz.Sliding.geometric_price
#print axioms Collatz.Sliding.geometric_price
#check Collatz.Sliding.weight_sum
#print axioms Collatz.Sliding.weight_sum
#check Collatz.Sliding.packing
#print axioms Collatz.Sliding.packing
#check Collatz.Sliding.aggregate
#print axioms Collatz.Sliding.aggregate
#check Collatz.Sliding.moment
#print axioms Collatz.Sliding.moment
#check Collatz.Sliding.estimate
#print axioms Collatz.Sliding.estimate
#check Collatz.Sliding.Rare.far
#print axioms Collatz.Sliding.Rare.far
#check Collatz.Sliding.Rare.fits
#print axioms Collatz.Sliding.Rare.fits
#check Collatz.Sliding.disjoint
#print axioms Collatz.Sliding.disjoint
#check Collatz.Sliding.cover
#print axioms Collatz.Sliding.cover

-- 5.4  lem:longcost  A renewal estimate
#check Collatz.Opening.cost_split
#print axioms Collatz.Opening.cost_split
#check Collatz.Opening.first_price
#print axioms Collatz.Opening.first_price
#check Collatz.Opening.reduction
#print axioms Collatz.Opening.reduction
#check Collatz.Opening.real_mean
#print axioms Collatz.Opening.real_mean
#check Collatz.Opening.binary_mean
#print axioms Collatz.Opening.binary_mean
#check Collatz.Opening.start_bound
#print axioms Collatz.Opening.start_bound
#check Collatz.Opening.iterate
#print axioms Collatz.Opening.iterate
#check Collatz.Opening.renewal
#print axioms Collatz.Opening.renewal
#check Collatz.Opening.credit_paid
#print axioms Collatz.Opening.credit_paid
#check Collatz.Opening.penalty_restart
#print axioms Collatz.Opening.penalty_restart
#check Collatz.Opening.conditional
#print axioms Collatz.Opening.conditional

-- 5.5  prop:sparsegrid  The sparse grid estimate
#check Collatz.SparseMoment.joint
#print axioms Collatz.SparseMoment.joint
#check Collatz.SparseMoment.compare
#print axioms Collatz.SparseMoment.compare
#check Collatz.SparseMoment.blend
#print axioms Collatz.SparseMoment.blend
#check Collatz.SparseMoment.raw_le
#print axioms Collatz.SparseMoment.raw_le
#check Collatz.SparseMoment.estimate
#print axioms Collatz.SparseMoment.estimate
#check Collatz.SparseMoment.sparse
#print axioms Collatz.SparseMoment.sparse

-- 6.1  lem:finitesep  Finite frequency separation
#check Collatz.Subspace.Grid.Same.certificate
#print axioms Collatz.Subspace.Grid.Same.certificate
#check Collatz.Subspace.Grid.sparse
#print axioms Collatz.Subspace.Grid.sparse
#check Collatz.Subspace.small_product
#print axioms Collatz.Subspace.small_product
#check Collatz.Subspace.uniform
#print axioms Collatz.Subspace.uniform
#check Collatz.Subspace.frequency_separation
#print axioms Collatz.Subspace.frequency_separation
#check Collatz.Subspace.frequency_scale
#print axioms Collatz.Subspace.frequency_scale
#check Collatz.Subspace.External.placeProduct
#print axioms Collatz.Subspace.External.placeProduct
#check Collatz.Subspace.External.primeParts
#print axioms Collatz.Subspace.External.primeParts
#check Collatz.Subspace.External.norm_of_integer
#print axioms Collatz.Subspace.External.norm_of_integer
#check Collatz.Subspace.External.product_eq
#print axioms Collatz.Subspace.External.product_eq
#check Collatz.Subspace.External.power_test
#print axioms Collatz.Subspace.External.power_test
#check Collatz.Subspace.External.places_iff
#print axioms Collatz.Subspace.External.places_iff
#check Collatz.Subspace.External.parts_bound
#print axioms Collatz.Subspace.External.parts_bound
#check Collatz.Subspace.External.schlickewei23_product
#print axioms Collatz.Subspace.External.schlickewei23_product

-- 6.2  lem:separate  Separation
#check Collatz.Subspace.scale_lower
#print axioms Collatz.Subspace.scale_lower
#check Collatz.Subspace.scale_height
#print axioms Collatz.Subspace.scale_height
#check Collatz.Subspace.height_power
#print axioms Collatz.Subspace.height_power
#check Collatz.Subspace.linear_compact
#print axioms Collatz.Subspace.linear_compact
#check Collatz.Subspace.linear_sparse
#print axioms Collatz.Subspace.linear_sparse

-- 6.3  lem:predict  Predictable pairs
#check Collatz.Conditioning.Predictable.estimate
#print axioms Collatz.Conditioning.Predictable.estimate
#check Collatz.Conditioning.gate_le
#print axioms Collatz.Conditioning.gate_le
#check Collatz.Conditioning.tilted_mean
#print axioms Collatz.Conditioning.tilted_mean
#check Collatz.Exchange.predictable
#print axioms Collatz.Exchange.predictable
#check Collatz.Exchange.weighted
#print axioms Collatz.Exchange.weighted
#check Collatz.Conditioning.predictable_pairs
#print axioms Collatz.Conditioning.predictable_pairs

-- 6.4  lem:holder  Two moment inequalities
#check Collatz.Moment.power_mean
#print axioms Collatz.Moment.power_mean
#check Collatz.Moment.retained
#print axioms Collatz.Moment.retained
#check Collatz.Moment.frequency_product
#print axioms Collatz.Moment.frequency_product
#check Collatz.Exchange.penalty
#print axioms Collatz.Exchange.penalty

-- 6.5  lem:short  Short records
#check Collatz.RunCost.restart
#print axioms Collatz.RunCost.restart
#check Collatz.RunCost.budget
#print axioms Collatz.RunCost.budget
#check Collatz.RunCost.record_sum
#print axioms Collatz.RunCost.record_sum
#check Collatz.RunCost.block
#print axioms Collatz.RunCost.block
#check Collatz.RunCost.short_record
#print axioms Collatz.RunCost.short_record
#check Collatz.RunCost.shifted_record
#print axioms Collatz.RunCost.shifted_record
#check Collatz.Moment.many_blocks
#print axioms Collatz.Moment.many_blocks
#check Collatz.Exchange.sparse_sum
#print axioms Collatz.Exchange.sparse_sum

-- 6.6  lem:aggregate  A maximum over entering counts
#check Collatz.Exchange.alerts_mean
#print axioms Collatz.Exchange.alerts_mean
#check Collatz.Exchange.envelope_attained
#print axioms Collatz.Exchange.envelope_attained
#check Collatz.Exchange.envelope_moment
#print axioms Collatz.Exchange.envelope_moment
#check Collatz.Exchange.many_segments
#print axioms Collatz.Exchange.many_segments
#check Collatz.Exchange.compare_row
#print axioms Collatz.Exchange.compare_row
#check Collatz.Exchange.aggregate
#print axioms Collatz.Exchange.aggregate
#check Collatz.Exchange.positive_bound
#print axioms Collatz.Exchange.positive_bound
#check Collatz.Exchange.remove_last
#print axioms Collatz.Exchange.remove_last
#check Collatz.Exchange.iterate
#print axioms Collatz.Exchange.iterate
#check Collatz.Conditioning.conditional
#print axioms Collatz.Conditioning.conditional
#check Collatz.Conditioning.at_mean
#print axioms Collatz.Conditioning.at_mean
#check Collatz.Opportunities.mean_mass
#print axioms Collatz.Opportunities.mean_mass

-- 6.7  prop:exchange  From local costs to a linear band
#check Collatz.Exchange.compact_sum
#print axioms Collatz.Exchange.compact_sum
#check Collatz.Exchange.compact_moment
#print axioms Collatz.Exchange.compact_moment
#check Collatz.Exchange.sparse_sum
#print axioms Collatz.Exchange.sparse_sum
#check Collatz.Exchange.sparse_moment
#print axioms Collatz.Exchange.sparse_moment
#check Collatz.Exchange.segment_moments
#print axioms Collatz.Exchange.segment_moments
#check Collatz.Exchange.rows
#print axioms Collatz.Exchange.rows
#check Collatz.Exchange.exchange
#print axioms Collatz.Exchange.exchange
#check Collatz.SparseMoment.band
#print axioms Collatz.SparseMoment.band
#check Collatz.Exchange.copies_lower
#print axioms Collatz.Exchange.copies_lower
#check Collatz.Exchange.copies_upper
#print axioms Collatz.Exchange.copies_upper
#check Collatz.Exchange.length_upper
#print axioms Collatz.Exchange.length_upper
#check Collatz.Exchange.copies_fit
#print axioms Collatz.Exchange.copies_fit
#check Collatz.Exchange.length_cost
#print axioms Collatz.Exchange.length_cost

-- 7.1  lem:swap  Exchange of two adjacent letters
#check Collatz.Rees.W_balanced
#print axioms Collatz.Rees.W_balanced
#check Collatz.Rees.Z_balanced
#print axioms Collatz.Rees.Z_balanced
#check Collatz.Rees.exchange_unit
#print axioms Collatz.Rees.exchange_unit
#check Collatz.Rees.Schedule.Swap.change_W
#print axioms Collatz.Rees.Schedule.Swap.change_W
#check Collatz.Rees.Schedule.Swap.change_Z
#print axioms Collatz.Rees.Schedule.Swap.change_Z
#check Collatz.Rees.Schedule.Swap.bound_W
#print axioms Collatz.Rees.Schedule.Swap.bound_W
#check Collatz.Rees.Schedule.Swap.bound_Z
#print axioms Collatz.Rees.Schedule.Swap.bound_Z
#check Collatz.Rees.Schedule.Swap.independent
#print axioms Collatz.Rees.Schedule.Swap.independent

-- 7.2  lem:large  Transferring the absolute sum
#check Collatz.Matching.formulaRaw
#print axioms Collatz.Matching.formulaRaw
#check Collatz.Matching.raw_large
#print axioms Collatz.Matching.raw_large
#check Collatz.Matching.freq_inj
#print axioms Collatz.Matching.freq_inj
#check Collatz.Matching.choose_multiple
#print axioms Collatz.Matching.choose_multiple
#check Collatz.Matching.multiplicity
#print axioms Collatz.Matching.multiplicity
#check Collatz.Matching.large_sum
#print axioms Collatz.Matching.large_sum
#check Collatz.Matching.brief_count
#print axioms Collatz.Matching.brief_count
#check Collatz.Matching.brief_sum
#print axioms Collatz.Matching.brief_sum
#check Collatz.Matching.raw_sum
#print axioms Collatz.Matching.raw_sum

-- 7.3  lem:opportunity  Finding an odd representative
#check Collatz.Rees.right_step
#print axioms Collatz.Rees.right_step
#check Collatz.Rees.even_step
#print axioms Collatz.Rees.even_step
#check Collatz.Rees.odd_step_unit
#print axioms Collatz.Rees.odd_step_unit
#check Collatz.Rees.even_fork
#print axioms Collatz.Rees.even_fork
#check Collatz.Rees.opportunity
#print axioms Collatz.Rees.opportunity
#check Collatz.Opportunities.extend_trial
#print axioms Collatz.Opportunities.extend_trial
#check Collatz.Opportunities.sparse_trial
#print axioms Collatz.Opportunities.sparse_trial
#check Collatz.Opportunities.compact_trial
#print axioms Collatz.Opportunities.compact_trial

-- 7.4  lem:mask  An auxiliary matching
#check Collatz.Matching.brief_success
#print axioms Collatz.Matching.brief_success
#check Collatz.Matching.brief_match
#print axioms Collatz.Matching.brief_match
#check Collatz.Matching.selected_pairs
#print axioms Collatz.Matching.selected_pairs
#check Collatz.Matching.brief_auxiliary
#print axioms Collatz.Matching.brief_auxiliary
#check Collatz.Opportunities.masked
#print axioms Collatz.Opportunities.masked

-- 7.5  lem:tilt  A comparison with frequency one
#check Collatz.Opportunities.choose_budget
#print axioms Collatz.Opportunities.choose_budget
#check Collatz.Opportunities.Budget.local_bound
#print axioms Collatz.Opportunities.Budget.local_bound
#check Collatz.Opportunities.Budget.all_starts
#print axioms Collatz.Opportunities.Budget.all_starts
#check Collatz.Opportunities.Budget.charge
#print axioms Collatz.Opportunities.Budget.charge
#check Collatz.Opportunities.Budget.tilt
#print axioms Collatz.Opportunities.Budget.tilt
#check Collatz.Opportunities.Budget.bounded_order
#print axioms Collatz.Opportunities.Budget.bounded_order
#check Collatz.Opportunities.Budget.one
#print axioms Collatz.Opportunities.Budget.one
#check Collatz.Opportunities.mark_comparison
#print axioms Collatz.Opportunities.mark_comparison
#check Collatz.Opportunities.young_mean
#print axioms Collatz.Opportunities.young_mean
#check Collatz.Opportunities.zero_rank
#print axioms Collatz.Opportunities.zero_rank
#check Collatz.Opportunities.no_mark_zero
#print axioms Collatz.Opportunities.no_mark_zero
#check Collatz.Opportunities.compact_trial
#print axioms Collatz.Opportunities.compact_trial
#check Collatz.Opportunities.compact_win
#print axioms Collatz.Opportunities.compact_win
#check Collatz.Opportunities.sparse_trial
#print axioms Collatz.Opportunities.sparse_trial
#check Collatz.Opportunities.sparse_win
#print axioms Collatz.Opportunities.sparse_win
#check Collatz.Opportunities.drift_even
#print axioms Collatz.Opportunities.drift_even
#check Collatz.Opportunities.Local.class_bound
#print axioms Collatz.Opportunities.Local.class_bound
#check Collatz.Opportunities.Local.windows
#print axioms Collatz.Opportunities.Local.windows
#check Collatz.Opportunities.uniform_compare
#print axioms Collatz.Opportunities.uniform_compare
#check Collatz.Opportunities.count_small
#print axioms Collatz.Opportunities.count_small
#check Collatz.Opportunities.count_end
#print axioms Collatz.Opportunities.count_end

-- 7.6  lem:small  Bounded orders
#check Collatz.Opportunities.frequency_one
#print axioms Collatz.Opportunities.frequency_one
#check Collatz.Opportunities.balance
#print axioms Collatz.Opportunities.balance
#check Collatz.Opportunities.from_exchange
#print axioms Collatz.Opportunities.from_exchange
#check Collatz.Precision.BriefEstimate
#print axioms Collatz.Precision.BriefEstimate

-- 7.7  lem:inversion  Product inversion
#check Collatz.Fourier.inversion
#print axioms Collatz.Fourier.inversion
#check Collatz.Fourier.pair_inversion
#print axioms Collatz.Fourier.pair_inversion
#check Collatz.Fourier.Sample.mass_identity
#print axioms Collatz.Fourier.Sample.mass_identity
#check Collatz.Fourier.Sample.product_error
#print axioms Collatz.Fourier.Sample.product_error
#check Collatz.Rees.raw_bound
#print axioms Collatz.Rees.raw_bound

-- 8.1  lem:mixlaw  Mixing over total times
#check Collatz.GapLaw.generating
#print axioms Collatz.GapLaw.generating
#check Collatz.GapLaw.normalized
#print axioms Collatz.GapLaw.normalized
#check Collatz.GapLaw.regroup
#print axioms Collatz.GapLaw.regroup
#check Collatz.GapLaw.geometric_prob
#print axioms Collatz.GapLaw.geometric_prob
#check Collatz.GapLaw.lower_tail
#print axioms Collatz.GapLaw.lower_tail
#check Collatz.GapLaw.absorbed
#print axioms Collatz.GapLaw.absorbed
#check Collatz.GapLaw.relative
#print axioms Collatz.GapLaw.relative
#check Collatz.GapLaw.upper
#print axioms Collatz.GapLaw.upper
#check Collatz.GapLaw.sigma_bound
#print axioms Collatz.GapLaw.sigma_bound
#check Collatz.GapLaw.by_total
#print axioms Collatz.GapLaw.by_total
