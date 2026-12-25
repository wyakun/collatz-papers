module

import Collatz

/-!
# Finite lemmas for internal blocks and successive conditional tests

The notes in blocks.md describe the hypotheses needed by an application.
These auxiliary lemmas do not presuppose any result about retained words.
-/

#check Collatz.Exchange.Interior.tail
#print axioms Collatz.Exchange.Interior.tail
#check Collatz.Exchange.Interior.split
#print axioms Collatz.Exchange.Interior.split
#check Collatz.Exchange.Interior.exterior
#print axioms Collatz.Exchange.Interior.exterior
#check Collatz.Exchange.Interior.contribution
#print axioms Collatz.Exchange.Interior.contribution
#check Collatz.Exchange.Interior.residue
#print axioms Collatz.Exchange.Interior.residue
#check Collatz.Exchange.Interior.angle
#print axioms Collatz.Exchange.Interior.angle
#check Collatz.Exchange.Interior.residue_spec
#print axioms Collatz.Exchange.Interior.residue_spec
#check Collatz.Exchange.Interior.angle_congr
#print axioms Collatz.Exchange.Interior.angle_congr
#check Collatz.Exchange.Interior.invisible
#print axioms Collatz.Exchange.Interior.invisible
#check Collatz.Exchange.Interior.rotate_fraction
#print axioms Collatz.Exchange.Interior.rotate_fraction
#check Collatz.Exchange.Interior.block_residue
#print axioms Collatz.Exchange.Interior.block_residue
#check Collatz.Exchange.Interior.block
#print axioms Collatz.Exchange.Interior.block
#check Collatz.Exchange.Interior.inside
#print axioms Collatz.Exchange.Interior.inside
#check Collatz.Exchange.Successive.cells
#print axioms Collatz.Exchange.Successive.cells
#check Collatz.Exchange.Successive.observe
#print axioms Collatz.Exchange.Successive.observe
#check Collatz.Exchange.Successive.disintegrate
#print axioms Collatz.Exchange.Successive.disintegrate
#check Collatz.Exchange.Successive.event
#print axioms Collatz.Exchange.Successive.event
#check Collatz.Exchange.Successive.control
#print axioms Collatz.Exchange.Successive.control
#check Collatz.Exchange.Successive.stage
#print axioms Collatz.Exchange.Successive.stage
#check Collatz.Exchange.Successive.stage_mean
#print axioms Collatz.Exchange.Successive.stage_mean
#check Collatz.Fourier.Ordered.mean_scale
#print axioms Collatz.Fourier.Ordered.mean_scale
#check Collatz.Fourier.Ordered.mean_difference
#print axioms Collatz.Fourier.Ordered.mean_difference
#check Collatz.Fourier.Ordered.mean_bound
#print axioms Collatz.Fourier.Ordered.mean_bound
#check Collatz.Fourier.Ordered.masked
#print axioms Collatz.Fourier.Ordered.masked
#check Collatz.Fourier.Ordered.Stage
#print axioms Collatz.Fourier.Ordered.Stage
#check Collatz.Fourier.Ordered.Trace
#print axioms Collatz.Fourier.Ordered.Trace
#check Collatz.Fourier.Ordered.success
#print axioms Collatz.Fourier.Ordered.success
#check Collatz.Fourier.Ordered.volume
#print axioms Collatz.Fourier.Ordered.volume
#check Collatz.Fourier.Ordered.growth
#print axioms Collatz.Fourier.Ordered.growth
#check Collatz.Fourier.Ordered.factor
#print axioms Collatz.Fourier.Ordered.factor
#check Collatz.Fourier.Ordered.avg
#print axioms Collatz.Fourier.Ordered.avg
#check Collatz.Fourier.Ordered.volume_pos
#print axioms Collatz.Fourier.Ordered.volume_pos
#check Collatz.Fourier.Ordered.growth_ge
#print axioms Collatz.Fourier.Ordered.growth_ge
#check Collatz.Fourier.Ordered.pointwise
#print axioms Collatz.Fourier.Ordered.pointwise
#check Collatz.Fourier.Ordered.avg_bound
#print axioms Collatz.Fourier.Ordered.avg_bound
#check Collatz.Fourier.Ordered.avg_scale
#print axioms Collatz.Fourier.Ordered.avg_scale
#check Collatz.Fourier.Ordered.avg_const
#print axioms Collatz.Fourier.Ordered.avg_const
#check Collatz.Fourier.Ordered.avg_sub
#print axioms Collatz.Fourier.Ordered.avg_sub
#check Collatz.Fourier.Ordered.avg_growth
#print axioms Collatz.Fourier.Ordered.avg_growth
#check Collatz.Fourier.Ordered.avg_error
#print axioms Collatz.Fourier.Ordered.avg_error
#check Collatz.Fourier.Ordered.weighted
#print axioms Collatz.Fourier.Ordered.weighted
#check Collatz.Fourier.Ordered.run
#print axioms Collatz.Fourier.Ordered.run
#check Collatz.Fourier.Ordered.commute
#print axioms Collatz.Fourier.Ordered.commute
#check Collatz.Fourier.Ordered.avg_mean
#print axioms Collatz.Fourier.Ordered.avg_mean
#check Collatz.Fourier.Ordered.run_eq
#print axioms Collatz.Fourier.Ordered.run_eq
#check Collatz.Fourier.Ordered.successive
#print axioms Collatz.Fourier.Ordered.successive
#check Collatz.Fourier.Ordered.factor_le
#print axioms Collatz.Fourier.Ordered.factor_le
#check Collatz.Fourier.Ordered.power_error
#print axioms Collatz.Fourier.Ordered.power_error
#check Collatz.Fourier.Ordered.uniform
#print axioms Collatz.Fourier.Ordered.uniform

#check Collatz.Exchange.FreeWord.subband
#print axioms Collatz.Exchange.FreeWord.subband
#check Collatz.Exchange.FreeWord.control_of_sum
#print axioms Collatz.Exchange.FreeWord.control_of_sum
#check Collatz.Exchange.FreeWord.stable_removed
#print axioms Collatz.Exchange.FreeWord.stable_removed
#check Collatz.Exchange.FreeWord.event
#print axioms Collatz.Exchange.FreeWord.event
#check Collatz.Exchange.FreeWord.control
#print axioms Collatz.Exchange.FreeWord.control
#check Collatz.Exchange.FreeWord.stage
#print axioms Collatz.Exchange.FreeWord.stage
#check Collatz.Exchange.FreeWord.stage_mean
#print axioms Collatz.Exchange.FreeWord.stage_mean
#check Collatz.Exchange.FreeWord.remove_mem
#print axioms Collatz.Exchange.FreeWord.remove_mem
#check Collatz.Exchange.FreeWord.zero_absent
#print axioms Collatz.Exchange.FreeWord.zero_absent
#check Collatz.Exchange.FreeWord.insert_mem
#print axioms Collatz.Exchange.FreeWord.insert_mem
#check Collatz.Exchange.FreeWord.erase_turn
#print axioms Collatz.Exchange.FreeWord.erase_turn
#check Collatz.Exchange.FreeWord.unpad
#print axioms Collatz.Exchange.FreeWord.unpad
#check Collatz.Exchange.FreeWord.localWord
#print axioms Collatz.Exchange.FreeWord.localWord
#check Collatz.Exchange.FreeWord.shift
#print axioms Collatz.Exchange.FreeWord.shift
#check Collatz.Exchange.FreeWord.offset
#print axioms Collatz.Exchange.FreeWord.offset
#check Collatz.Exchange.FreeWord.triple_mod
#print axioms Collatz.Exchange.FreeWord.triple_mod
