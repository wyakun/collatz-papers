module

public import Collatz.Sliding.Individual

/-!
# The total length price at an active scale
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {p : ℝ} {K : ℕ}

lemma small_product (hp : Bias p) (ha : Active p K) :
    p*(size p K:ℝ) ≤ 5*(period K:ℝ)^4 := by
  have hl : 1 ≤ (period K:ℝ) := by linarith [period_real K]
  have hs : (length K:ℝ) ≤ 3*(period K:ℝ)^10 := by
    have h : (length K:ℝ) ≤ 3*(span K:ℝ) := by exact_mod_cast full K
    rw [span,Nat.cast_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by norm_num))
  rw [size_eq,Nat.cast_add]
  have hh := mul_le_mul_of_nonneg_left hs hp.1.le
  linarith only [hh,ha.2,hp.2,smooth_upper hp K,one_le_pow₀ hl (n:=4)]

lemma geometric_size (K : ℕ) :
    (period K:ℝ)^4 ≤ (1/2:ℝ)^K*span K := by
  have ht := period_real K
  have hh : (2:ℝ)^K ≤ (period K:ℝ)^4 := by
    refine le_trans ?_ (show (period K:ℝ) ≤ (period K:ℝ)^4 from by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ period K) (by decide : 1 ≤ 4))
    rw [period,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [span,Nat.cast_pow,div_pow,one_pow,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (period K:ℝ)^4)).trans_eq
    (by ring)

theorem weight_bound (hp : Bias p) (ha : Active p K) :
    weight p K ≤ 5*(((K:ℝ)+1)*(1/2:ℝ)^K) := by
  have hs : 0 < (span K:ℝ) := by exact_mod_cast span_pos K
  rw [weight,div_le_iff₀ hs]
  have h := (small_product hp ha).trans
    (mul_le_mul_of_nonneg_left (geometric_size K) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (K:ℝ)+1)]

end

end Collatz.Sliding
