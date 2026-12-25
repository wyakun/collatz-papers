module

import Collatz

/-!
# Public results, applications and limits

See verification.md for the scope of the linked results. The paired
commands print both the full type and the kernel axiom dependencies.
-/

-- 1.1  thm:odd  Iteration from the least representative
#check Collatz.Precision.Conclusions.odd
#print axioms Collatz.Precision.Conclusions.odd
#check Collatz.Rees.Schedule.actual_pair
#print axioms Collatz.Rees.Schedule.actual_pair

-- 1.2  thm:joint  Joint residues
#check Collatz.Precision.Conclusions.pairs
#print axioms Collatz.Precision.Conclusions.pairs
#check Collatz.Precision.Conclusions.unreduced
#print axioms Collatz.Precision.Conclusions.unreduced
#check Collatz.Precision.Conclusions.joint_residues
#print axioms Collatz.Precision.Conclusions.joint_residues

-- 1.3  thm:window  Joint residues and a real window
#check Collatz.Precision.JointWindow.joint_window
#print axioms Collatz.Precision.JointWindow.joint_window
#check Collatz.Precision.JointWindow.actual_window
#print axioms Collatz.Precision.JointWindow.actual_window
#check Collatz.Precision.Conclusions.joint_windows
#print axioms Collatz.Precision.Conclusions.joint_windows

-- 1.4  cor:word  A prescribed future word
#check Collatz.Precision.JointWindow.future_word
#print axioms Collatz.Precision.JointWindow.future_word
#check Collatz.Continuation.starting_class
#print axioms Collatz.Continuation.starting_class
#check Collatz.Continuation.Predictions
#print axioms Collatz.Continuation.Predictions
#check Collatz.Precision.Conclusions.joint_predictions
#print axioms Collatz.Precision.Conclusions.joint_predictions

-- 1.5  thm:real  Real projections
#check Collatz.Precision.Conclusions.intervals
#print axioms Collatz.Precision.Conclusions.intervals

-- 2.4  thm:band  A positive estimate for exchanges
#check Collatz.SparseMoment.band
#print axioms Collatz.SparseMoment.band
#check Collatz.Precision.Exchange
#print axioms Collatz.Precision.Exchange
#check Collatz.Precision.SumBound
#print axioms Collatz.Precision.SumBound

-- 6.8  prop:blocks  One matching for linear initial exponents
#check Collatz.Exchange.LargeShifts.separation
#print axioms Collatz.Exchange.LargeShifts.separation
#check Collatz.Exchange.LargeShifts.moment
#print axioms Collatz.Exchange.LargeShifts.moment
#check Collatz.Exchange.LargeShifts.rows
#print axioms Collatz.Exchange.LargeShifts.rows
#check Collatz.Exchange.LargeShifts.uniform
#print axioms Collatz.Exchange.LargeShifts.uniform
#check Collatz.Matching.DisjointPairs
#print axioms Collatz.Matching.DisjointPairs
#check Collatz.Matching.positive
#print axioms Collatz.Matching.positive

-- 6.9  cor:conditional  Conditional Fourier sums and translated intervals
#check Collatz.Matching.Fibres.restrict_stable
#print axioms Collatz.Matching.Fibres.restrict_stable
#check Collatz.Matching.Fibres.conditional_band
#print axioms Collatz.Matching.Fibres.conditional_band
#check Collatz.Matching.Fibres.weighted
#print axioms Collatz.Matching.Fibres.weighted
#check Collatz.Matching.Fibres.weighted_relative
#print axioms Collatz.Matching.Fibres.weighted_relative
#check Collatz.Fourier.Sample.move_error
#print axioms Collatz.Fourier.Sample.move_error
#check Collatz.Exchange.BlockLaw.left_near
#print axioms Collatz.Exchange.BlockLaw.left_near
#check Collatz.Exchange.BlockLaw.right_near
#print axioms Collatz.Exchange.BlockLaw.right_near
#check Collatz.Exchange.BlockLaw.conditional_windows
#print axioms Collatz.Exchange.BlockLaw.conditional_windows
#check Collatz.Exchange.BlockLaw.near_band
#print axioms Collatz.Exchange.BlockLaw.near_band
#check Collatz.Exchange.BlockLaw.conditional_coordinates
#print axioms Collatz.Exchange.BlockLaw.conditional_coordinates
#check Collatz.Matching.Fibres.Stable
#print axioms Collatz.Matching.Fibres.Stable
#check Collatz.Exchange.BlockLaw.Windows
#print axioms Collatz.Exchange.BlockLaw.Windows
#check Collatz.Exchange.BlockLaw.Windows.on_support
#print axioms Collatz.Exchange.BlockLaw.Windows.on_support
#check Collatz.Exchange.BlockLaw.exceptional_mass
#print axioms Collatz.Exchange.BlockLaw.exceptional_mass

-- 6.10  cor:freeblock  A block with a free first letter
#check Collatz.Exchange.FreeWord.blocks
#print axioms Collatz.Exchange.FreeWord.blocks
#check Collatz.Exchange.FreeWord.padding
#print axioms Collatz.Exchange.FreeWord.padding
#check Collatz.Exchange.FreeWord.local_bits
#print axioms Collatz.Exchange.FreeWord.local_bits
#check Collatz.Exchange.FreeWord.local_end
#print axioms Collatz.Exchange.FreeWord.local_end
#check Collatz.Exchange.FreeWord.numerator
#print axioms Collatz.Exchange.FreeWord.numerator
#check Collatz.Exchange.FreeWord.triple
#print axioms Collatz.Exchange.FreeWord.triple
#check Collatz.Fourier.Sample.triple_transform
#print axioms Collatz.Fourier.Sample.triple_transform
#check Collatz.Fourier.Sample.triple_error
#print axioms Collatz.Fourier.Sample.triple_error
#check Collatz.Exchange.FreeWord.target_near
#print axioms Collatz.Exchange.FreeWord.target_near
#check Collatz.Exchange.FreeWord.Controls
#print axioms Collatz.Exchange.FreeWord.Controls
#check Collatz.Exchange.FreeWord.conditional_free
#print axioms Collatz.Exchange.FreeWord.conditional_free

-- 8.2  cor:rees  The two push-forward bounds
#check Collatz.SparseMoment.rees
#print axioms Collatz.SparseMoment.rees
#check Collatz.Precision.Conclusions.rees_one
#print axioms Collatz.Precision.Conclusions.rees_one
#check Collatz.Precision.Conclusions.rees_four_one
#print axioms Collatz.Precision.Conclusions.rees_four_one
#check Collatz.Rees.Schedule.digit_residue
#print axioms Collatz.Rees.Schedule.digit_residue
#check Collatz.Precision.Geometric.suffix_eq
#print axioms Collatz.Precision.Geometric.suffix_eq
#check Collatz.Precision.Geometric.digitSum_eq
#print axioms Collatz.Precision.Geometric.digitSum_eq
#check Collatz.Precision.Geometric.push_forwards
#print axioms Collatz.Precision.Geometric.push_forwards
#check Collatz.Precision.Conclusions.rees_criterion
#print axioms Collatz.Precision.Conclusions.rees_criterion
#check Collatz.Precision.carry_cover
#print axioms Collatz.Precision.carry_cover
#check Collatz.Precision.endpoint_of_digits
#print axioms Collatz.Precision.endpoint_of_digits
#check Collatz.Precision.rees_one_of_digits
#print axioms Collatz.Precision.rees_one_of_digits

-- 8.3  cor:actualpair  A joint law for the actual pair
#check Collatz.Rees.Schedule.joint_error
#print axioms Collatz.Rees.Schedule.joint_error
#check Collatz.Precision.Conclusions.pairs
#print axioms Collatz.Precision.Conclusions.pairs
#check Collatz.Precision.Conclusions.conditional_law
#print axioms Collatz.Precision.Conclusions.conditional_law

-- 8.4  cor:future  Future waiting times and decrease
#check Collatz.Continuation.Predictions
#print axioms Collatz.Continuation.Predictions
#check Collatz.Continuation.future_class
#print axioms Collatz.Continuation.future_class
#check Collatz.Continuation.model_product
#print axioms Collatz.Continuation.model_product
#check Collatz.Continuation.long_change
#print axioms Collatz.Continuation.long_change
#check Collatz.Continuation.fast_change
#print axioms Collatz.Continuation.fast_change
#check Collatz.Continuation.deterministic
#print axioms Collatz.Continuation.deterministic
#check Collatz.Continuation.Source.atom
#print axioms Collatz.Continuation.Source.atom
#check Collatz.Continuation.Source.variation
#print axioms Collatz.Continuation.Source.variation
#check Collatz.Continuation.Source.descent
#print axioms Collatz.Continuation.Source.descent
#check Collatz.Continuation.window
#print axioms Collatz.Continuation.window
#check Collatz.Continuation.starting_class
#print axioms Collatz.Continuation.starting_class
#check Collatz.Precision.Conclusions.predictions_mono
#print axioms Collatz.Precision.Conclusions.predictions_mono
#check Collatz.Precision.Conclusions.joint_predictions
#print axioms Collatz.Precision.Conclusions.joint_predictions

-- 8.5  cor:reesdecrease  A simultaneous decrease from the odd endpoint
#check Collatz.Continuation.fails
#print axioms Collatz.Continuation.fails
#check Collatz.Continuation.rate_comparison
#print axioms Collatz.Continuation.rate_comparison
#check Collatz.Continuation.rate_budget
#print axioms Collatz.Continuation.rate_budget
#check Collatz.Continuation.Predictions.decrease
#print axioms Collatz.Continuation.Predictions.decrease
#check Collatz.Continuation.rees_decrease
#print axioms Collatz.Continuation.rees_decrease

-- 8.6  thm:translated  A fixed number of odd inputs on a translated interval
#check Collatz.IntegerWindow.FitsInterval
#print axioms Collatz.IntegerWindow.FitsInterval
#check Collatz.IntegerWindow.starts
#print axioms Collatz.IntegerWindow.starts
#check Collatz.IntegerWindow.count
#print axioms Collatz.IntegerWindow.count
#check Collatz.IntegerWindow.local_bound
#print axioms Collatz.IntegerWindow.local_bound
#check Collatz.IntegerWindow.sum_bound
#print axioms Collatz.IntegerWindow.sum_bound
#check Collatz.IntegerWindow.translated
#print axioms Collatz.IntegerWindow.translated
#check Collatz.IntegerWindow.unrestricted
#print axioms Collatz.IntegerWindow.unrestricted
#check Collatz.IntegerWindow.split_class
#print axioms Collatz.IntegerWindow.split_class
#check Collatz.IntegerWindow.predecessor_iff
#print axioms Collatz.IntegerWindow.predecessor_iff
#check Collatz.IntegerWindow.predecessor_count
#print axioms Collatz.IntegerWindow.predecessor_count
#check Collatz.IntegerWindow.third
#print axioms Collatz.IntegerWindow.third
#check Collatz.IntegerWindow.all_starts
#print axioms Collatz.IntegerWindow.all_starts

-- 8.7  cor:flanks  Fixed words before and after the interval test
#check Collatz.IntegerWindow.select_class
#print axioms Collatz.IntegerWindow.select_class
#check Collatz.IntegerWindow.suffix
#print axioms Collatz.IntegerWindow.suffix
#check Collatz.IntegerWindow.prefix_map
#print axioms Collatz.IntegerWindow.prefix_map
#check Collatz.IntegerWindow.frame_count
#print axioms Collatz.IntegerWindow.frame_count
#check Collatz.IntegerWindow.expected_eq
#print axioms Collatz.IntegerWindow.expected_eq
#check Collatz.IntegerWindow.fixed_words
#print axioms Collatz.IntegerWindow.fixed_words
#check Collatz.IntegerWindow.placed
#print axioms Collatz.IntegerWindow.placed
#check Collatz.IntegerWindow.placed_count
#print axioms Collatz.IntegerWindow.placed_count
#check Collatz.IntegerWindow.freeFramed
#print axioms Collatz.IntegerWindow.freeFramed
#check Collatz.IntegerWindow.free_frame_count
#print axioms Collatz.IntegerWindow.free_frame_count
#check Collatz.IntegerWindow.free_expected_eq
#print axioms Collatz.IntegerWindow.free_expected_eq
#check Collatz.IntegerWindow.free_fixed_words
#print axioms Collatz.IntegerWindow.free_fixed_words

-- 8.8  prop:limits  Atom and support restrictions
#check Collatz.Precision.Limits.all_ones
#print axioms Collatz.Precision.Limits.all_ones
#check Collatz.Precision.Limits.support
#print axioms Collatz.Precision.Limits.support
#check Collatz.Precision.Limits.compare_base
#print axioms Collatz.Precision.Limits.compare_base
#check Collatz.Precision.Limits.raw
#print axioms Collatz.Precision.Limits.raw
#check Collatz.Precision.Limits.actual
#print axioms Collatz.Precision.Limits.actual
#check Collatz.Precision.Limits.cell_count
#print axioms Collatz.Precision.Limits.cell_count
