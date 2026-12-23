module

import Collatz.Boundary.OddShift

/-! Statements and kernel dependencies for the second shift in the paper on first descent. -/

#check Collatz.Powers.Second.initial_odd
#print axioms Collatz.Powers.Second.initial_odd

#check Collatz.Powers.Second.odd_suffix
#print axioms Collatz.Powers.Second.odd_suffix

#check Collatz.Powers.Second.initial_even
#print axioms Collatz.Powers.Second.initial_even

#check Collatz.Powers.Second.initial_ones
#print axioms Collatz.Powers.Second.initial_ones

#check Collatz.Powers.Second.join_identity
#print axioms Collatz.Powers.Second.join_identity

#check Collatz.Powers.Second.odd_degree_suffix
#print axioms Collatz.Powers.Second.odd_degree_suffix

#check Collatz.Powers.Second.even_pair
#print axioms Collatz.Powers.Second.even_pair

#check Collatz.Powers.Second.even_degree_suffix
#print axioms Collatz.Powers.Second.even_degree_suffix

#check Collatz.Powers.Second.prefix_count
#print axioms Collatz.Powers.Second.prefix_count

#check Collatz.Powers.Second.word_eq
#print axioms Collatz.Powers.Second.word_eq

#check Collatz.Powers.Second.counted_meeting
#print axioms Collatz.Powers.Second.counted_meeting

#check Collatz.Powers.Second.suffix_mod_iff
#print axioms Collatz.Powers.Second.suffix_mod_iff

#check Collatz.Powers.Second.suffix_uniform
#print axioms Collatz.Powers.Second.suffix_uniform

#check Collatz.Powers.Second.shell_sum
#print axioms Collatz.Powers.Second.shell_sum

#check Collatz.Powers.Second.pure_word
#print axioms Collatz.Powers.Second.pure_word

#check Collatz.Powers.Second.word_distribution
#print axioms Collatz.Powers.Second.word_distribution

#check Collatz.Powers.Second.shifted_sign
#print axioms Collatz.Powers.Second.shifted_sign

#check Collatz.Powers.Second.actual_survival
#print axioms Collatz.Powers.Second.actual_survival

#check Collatz.Powers.Second.actual_endpoint
#print axioms Collatz.Powers.Second.actual_endpoint

#check Collatz.Powers.Second.even_fails
#print axioms Collatz.Powers.Second.even_fails

#check Collatz.Powers.Second.zero_contribution
#print axioms Collatz.Powers.Second.zero_contribution

#check Collatz.Powers.Second.positive_contribution
#print axioms Collatz.Powers.Second.positive_contribution

#check Collatz.Powers.Second.compute_survival
#print axioms Collatz.Powers.Second.compute_survival

#check Collatz.Powers.Second.survival_paths
#print axioms Collatz.Powers.Second.survival_paths

#check Collatz.Powers.Second.sample_fourteen
#print axioms Collatz.Powers.Second.sample_fourteen

-- Exact fair-word survival for odd degrees, Corollary 7.7.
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
