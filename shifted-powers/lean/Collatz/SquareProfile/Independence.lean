module

public import Collatz.SquareProfile.Conditioning

/-!
# The limiting valuation laws and independence under each conditioning
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

lemma conditional_sum (c : Condition) (t : ℕ) : Summable (conditioned c t) :=
  (array_sum (t := t) (event c)).div_const _

lemma conditional_mass (c : Condition) :
    ∀ᶠ t in atTop, total (conditioned c t) = 1 := by
  filter_upwards [observed_pos c,eventually_gt_atTop 0] with t ht hp
  rw [← norm_observed c hp]
  exact norm_total ht

theorem valuation_limit (c : Condition) :
    Tendsto (fun t => gap (first (conditioned c t)) (normalized (leftWeight c)))
      atTop (𝓝 0) := by
  apply small_of_abs (conditional_limit c)
  apply Eventually.of_forall
  intro t
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have hu := first_gap (conditional_sum c t)
    (tensor_sum (norm_sum (left_sum c)) (norm_sum (right_sum c t)))
  rw [first_tensor _ (norm_total (tilt_slope.odds.1.trans_le (right_lower c t)))] at hu
  exact hu

theorem high_valuation :
    Tendsto (fun t => ∑' k, |first (conditioned high t) k -
      (1-rho 2 slope)*rho 2 slope ^ k|) atTop (𝓝 0) := by
  apply (valuation_limit high).congr'
  apply Eventually.of_forall
  intro t
  apply tsum_congr
  intro k
  simp only [normalized,total,leftWeight,
    tsum_geometric_of_lt_one geometric_square.1.le geometric_square.2,div_inv_eq_mul]
  rw [mul_comm]

theorem safe_valuation :
    Tendsto (fun t => ∑' k, |first (conditioned safe t) k -
      rho 2 slope ^ k * standard.flip.U (launch 2 k) / A₂|) atTop (𝓝 0) :=
  valuation_limit safe

theorem independence (c : Condition) :
    Tendsto (fun t => gap (conditioned c t)
      (tensor (first (conditioned c t)) (second (conditioned c t)))) atTop (𝓝 0) := by
  have hu := (conditional_limit c).const_mul 3
  rw [mul_zero] at hu
  apply small_of_abs hu
  filter_upwards [conditional_mass c,eventually_gt_atTop 0] with t hm ht
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have hn : ∀ z, 0 ≤ conditioned c t z := by
    rw [← norm_observed c ht]
    exact norm_nonneg (obs_nonneg c t)
  exact independence_gap (conditional_sum c t) hn hm (norm_sum (left_sum c))
    (norm_nonneg (left_nonneg c)) (norm_total (left_pos c))
    (norm_sum (right_sum c t)) (norm_total (tilt_slope.odds.1.trans_le (right_lower c t)))

end

end Collatz.SquareProfile
