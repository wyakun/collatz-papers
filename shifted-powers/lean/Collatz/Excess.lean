module

public import Collatz.SquareProfile.Independence
public import Collatz.HigherProfile.Conditioned

/-!
# The two excess distributions in Corollary 6.2

Marginalization is a contraction in absolute sum. The survival weights
vary with the phase, whereas the common endpoint factor cancels.
-/

@[expose] public section

namespace Collatz

open Filter Topology SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs)

noncomputable section

theorem SquareProfile.excess (c : Condition) :
    Tendsto (fun t => gap (second (conditioned c t)) (normalized (rightWeight c t)))
      atTop (𝓝 0) := by
  apply small_of_abs (conditional_limit c)
  filter_upwards with t
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have h := second_gap (conditional_sum c t)
    (tensor_sum (norm_sum (left_sum c)) (norm_sum (right_sum c t)))
  rwa [second_tensor (norm_total (left_pos c))] at h

theorem HigherProfile.excess {d : ℕ} (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (second (HigherProfile.law d c t))
      (normalized (HigherProfile.right d c t))) atTop (𝓝 0) := by
  apply small_of_abs (HigherProfile.conditional hd c)
  filter_upwards [HigherProfile.grid_active hd, HigherProfile.grid_floor hd] with t ht hg
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have h₀ : 0 < total (massGrid (qd d) d t) := by linarith
  have h := second_gap (HigherProfile.law_sum d c t)
    (tensor_sum (norm_sum ht) (norm_sum (HigherProfile.sum_right hd c t)))
  rwa [second_tensor (norm_total h₀)] at h

private lemma geom_normalized {x : ℝ} (hx : 0 < x ∧ x < 1) (v : ℝ) (h : ℕ) :
    normalized (fun j : ℕ => x ^ ((j:ℝ)+v)) h = (1-x)*x^h := by
  simp only [normalized, total, rpow_add hx.1, rpow_natCast, tsum_mul_right,
    tsum_geometric_of_lt_one hx.1.le hx.2]
  have hp := rpow_pos_of_pos hx.1 v
  have hn := sub_pos.mpr hx.2
  field_simp

theorem SquareProfile.high_excess (t h : ℕ) :
    normalized (rightWeight high t) h = (1-Z slope) * Z slope ^ h :=
  geom_normalized tilt_slope.odds (phase t) h

theorem HigherProfile.high_excess {d : ℕ} (hd : 3 ≤ d) (t h : ℕ) :
    normalized (HigherProfile.right d high t) h = (1-Z (qd d)) * Z (qd d) ^ h := by
  have he : HigherProfile.right d high t =
      fun j : ℕ => Z (qd d) ^ ((j:ℝ) + phase t) := by
    funext j
    rw [HigherProfile.right_eq hd, Reversal.restriction, mul_one]
  rw [he]
  exact geom_normalized (tilt_qd hd).odds (phase t) h

end

end Collatz
