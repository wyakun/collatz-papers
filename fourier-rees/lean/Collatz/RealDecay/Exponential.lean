module

public import Collatz.RealDecay.Cost

/-!
# The real observation and the uniform compact record bound
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

theorem realCut {C : ℝ} (hC : 0 < C) (hb : Bound C) : BinaryExit.RealCut := by
  intro d β hd hβ
  obtain ⟨j,hj,hl⟩ := cutoff C
  let b := min (log 2) (β/20)
  have hb' : 0 < b := lt_min (Real.log_pos (by norm_num)) (by positivity)
  let L := max (major d b) (exp (b/32*j))
  have hL : 0 < L := (major_pos hd b).trans_le (le_max_left _ _)
  refine ⟨b/32,L,by positivity,hL,?_⟩
  intro p h₁ h₂ H N hN u e k i
  rcases le_total j i with hi|hi
  · have h := real_estimate hd h₁ h₂ hC hb rfl (hj.trans hi) (hl i hi) hN hβ u e k
    have hs := coarse hd hb' (min_le_left _ _) (min_le_right _ _) (rfl : level i = level i)
    exact (h.trans hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  have hs := initial_bound (by positivity : 0 < b/32) hi
  exact ((at_most_one hp hβ H i u e k).trans hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

theorem first_observation (h : Collatz.Separation.External.BLS) : Watch.Observation := by
  obtain ⟨C,hC,hb⟩ := from_bls h
  exact BinaryExit.observation (realCut hC hb)

theorem records (h : Collatz.Separation.External.BLS) : Exchange.Compact :=
  Watch.compact (first_observation h)

end

end Collatz.RealDecay
