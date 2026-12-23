module

import Collatz.Powers.Probability

/-! Exact parity law and integer event counts. -/

#check Collatz.Powers.block_card
#print axioms Collatz.Powers.block_card

#check Collatz.Powers.cutoff_iff
#print axioms Collatz.Powers.cutoff_iff

#check Collatz.Powers.cutoff_le
#print axioms Collatz.Powers.cutoff_le

#check Collatz.Powers.split_block
#print axioms Collatz.Powers.split_block

#check Collatz.Powers.word_distribution
#print axioms Collatz.Powers.word_distribution

#check Collatz.affine
#print axioms Collatz.affine

#check Collatz.offset_bound
#print axioms Collatz.offset_bound

#check Collatz.offset_bound_mono
#print axioms Collatz.offset_bound_mono

#check Collatz.distinct_powers
#print axioms Collatz.distinct_powers

#check Collatz.sign_test
#print axioms Collatz.sign_test

#check Collatz.Powers.power_start
#print axioms Collatz.Powers.power_start

#check Collatz.Powers.shifted_sign
#print axioms Collatz.Powers.shifted_sign

#check Collatz.Powers.actual_survival
#print axioms Collatz.Powers.actual_survival

#check Collatz.Powers.actual_endpoint
#print axioms Collatz.Powers.actual_endpoint

#check Collatz.Powers.Safe.high
#print axioms Collatz.Powers.Safe.high

#check Collatz.bits_succ_iff
#print axioms Collatz.bits_succ_iff

#check Collatz.next_mod_iff
#print axioms Collatz.next_mod_iff

#check Collatz.bits_iff
#print axioms Collatz.bits_iff

#check Collatz.bits_card
#print axioms Collatz.bits_card

#check Collatz.word_bijective
#print axioms Collatz.word_bijective

#check Collatz.parity_bijective
#print axioms Collatz.parity_bijective

#check Collatz.ones_bits
#print axioms Collatz.ones_bits

#check Collatz.Powers.zeros_odd
#print axioms Collatz.Powers.zeros_odd

#check Collatz.Powers.zeros_even
#print axioms Collatz.Powers.zeros_even

#check Collatz.Powers.forced_divisibility
#print axioms Collatz.Powers.forced_divisibility

#check Collatz.Powers.precision_order
#print axioms Collatz.Powers.precision_order

#check Collatz.Powers.power_precision
#print axioms Collatz.Powers.power_precision

#check Collatz.Powers.afterZeros_exact
#print axioms Collatz.Powers.afterZeros_exact

#check Collatz.Powers.afterZeros_iff
#print axioms Collatz.Powers.afterZeros_iff

#check Collatz.Powers.progression_precision
#print axioms Collatz.Powers.progression_precision

#check Collatz.Powers.run_ones
#print axioms Collatz.Powers.run_ones

#check Collatz.Powers.run_ones_odd
#print axioms Collatz.Powers.run_ones_odd

#check Collatz.Powers.run_zeros
#print axioms Collatz.Powers.run_zeros

#check Collatz.Powers.run_zeros_even
#print axioms Collatz.Powers.run_zeros_even

#check Collatz.Powers.shell_odd
#print axioms Collatz.Powers.shell_odd

#check Collatz.Powers.after_ones
#print axioms Collatz.Powers.after_ones

#check Collatz.Powers.shell_even
#print axioms Collatz.Powers.shell_even

#check Collatz.Powers.after_prefix
#print axioms Collatz.Powers.after_prefix

#check Collatz.Powers.shell_word
#print axioms Collatz.Powers.shell_word

#check Collatz.Powers.split_range
#print axioms Collatz.Powers.split_range

#check Collatz.Powers.uniform_range
#print axioms Collatz.Powers.uniform_range

#check Collatz.Powers.uniform_empty
#print axioms Collatz.Powers.uniform_empty

#check Collatz.Powers.class_uniform
#print axioms Collatz.Powers.class_uniform

#check Collatz.Powers.odd_uniform
#print axioms Collatz.Powers.odd_uniform

#check Collatz.Powers.split_offsets
#print axioms Collatz.Powers.split_offsets

#check Collatz.Powers.shell_index
#print axioms Collatz.Powers.shell_index

#check Collatz.Powers.enough_bits
#print axioms Collatz.Powers.enough_bits

#check Collatz.Powers.free_le
#print axioms Collatz.Powers.free_le

#check Collatz.Powers.shell_sum
#print axioms Collatz.Powers.shell_sum

#check Collatz.Powers.pure_word
#print axioms Collatz.Powers.pure_word

#check Collatz.Powers.tail_sum
#print axioms Collatz.Powers.tail_sum

#check Collatz.Powers.fill_injective
#print axioms Collatz.Powers.fill_injective

#check Collatz.Powers.ones_fill
#print axioms Collatz.Powers.ones_fill

#check Collatz.Powers.pattern_not_allOdd
#print axioms Collatz.Powers.pattern_not_allOdd

#check Collatz.Powers.event_law
#print axioms Collatz.Powers.event_law

#check Collatz.Powers.pure_count
#print axioms Collatz.Powers.pure_count

#check Collatz.Powers.survival_event
#print axioms Collatz.Powers.survival_event

#check Collatz.Powers.endpoint_event
#print axioms Collatz.Powers.endpoint_event

#check Collatz.Powers.count_bounds
#print axioms Collatz.Powers.count_bounds

#check Collatz.Powers.normalized_shell
#print axioms Collatz.Powers.normalized_shell

#check Collatz.Powers.normalized_tail
#print axioms Collatz.Powers.normalized_tail

#check Collatz.Powers.probability_law
#print axioms Collatz.Powers.probability_law

#check Collatz.Powers.survival_law
#print axioms Collatz.Powers.survival_law

#check Collatz.Powers.endpoint_law
#print axioms Collatz.Powers.endpoint_law

#check Collatz.Powers.probability_bounds
#print axioms Collatz.Powers.probability_bounds

#check Collatz.Powers.conditional_ratio
#print axioms Collatz.Powers.conditional_ratio

#check Collatz.Powers.ones_startBit
#print axioms Collatz.Powers.ones_startBit

#check Collatz.Powers.valid_step
#print axioms Collatz.Powers.valid_step

#check Collatz.Powers.sum_startBit
#print axioms Collatz.Powers.sum_startBit

#check Collatz.Powers.paths_count
#print axioms Collatz.Powers.paths_count

#check Collatz.Powers.prefix_iff
#print axioms Collatz.Powers.prefix_iff

#check Collatz.Powers.fill_valid
#print axioms Collatz.Powers.fill_valid

#check Collatz.Powers.branch_count
#print axioms Collatz.Powers.branch_count

#check Collatz.Powers.valid_safe
#print axioms Collatz.Powers.valid_safe

#check Collatz.Powers.valid_high
#print axioms Collatz.Powers.valid_high

#check Collatz.Powers.compute_event
#print axioms Collatz.Powers.compute_event

#check Collatz.Powers.compute_survival
#print axioms Collatz.Powers.compute_survival

#check Collatz.Powers.compute_endpoint
#print axioms Collatz.Powers.compute_endpoint

#check Collatz.Powers.zeros_two
#print axioms Collatz.Powers.zeros_two

#check Collatz.Powers.zeros_three
#print axioms Collatz.Powers.zeros_three

#check Collatz.Powers.zeros_four
#print axioms Collatz.Powers.zeros_four

#check Collatz.Powers.sample_fourteen
#print axioms Collatz.Powers.sample_fourteen
