module

public import Collatz.HigherProfile.Probability

/-!
# Total variation for the valuation and asymptotic independence
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d : ℕ}

theorem valuation (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (first (law d c t)) (normalized (massGrid (qd d) d t)))
      atTop (𝓝 0) := by
  apply small_of_abs (HigherProfile.conditional hd c)
  filter_upwards [grid_active hd] with t ht
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have hu := first_gap (law_sum d c t)
    (tensor_sum (norm_sum ht) (norm_sum (sum_right hd c t)))
  rw [first_tensor _ (norm_total ((lower_pos hd).trans_le (right_min hd c t)))] at hu
  exact hu

theorem independent (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (law d c t)
      (tensor (first (law d c t)) (second (law d c t)))) atTop (𝓝 0) := by
  have hh := (HigherProfile.conditional hd c).const_mul 3
  rw [mul_zero] at hh
  apply small_of_abs hh
  filter_upwards [grid_active hd,grid_floor hd,eventually_gt_atTop 0] with t ht hg hp
  rw [abs_of_nonneg (gap_nonneg _ _)]
  have h₀ : 0 < total (massGrid (qd d) d t) := by linarith
  exact independence_gap (law_sum _ _ _) (law_nn hp d c) (law_mass hd hp c)
    (norm_sum ht) (norm_nonneg (grid_nn (tilt_qd hd).bias _ _)) (norm_total h₀)
    (norm_sum (sum_right hd c t)) (norm_total ((lower_pos hd).trans_le (right_min hd c t)))

lemma remove_norm {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (h : 0 < total a) :
    gap (normalized a) a = |1-total a| := by
  have he (k : ℕ) : |normalized a k - a k| = normalized a k * |1-total a| := by
    have hm : normalized a k * total a = a k := div_mul_cancel₀ _ h.ne'
    calc
      _ = |normalized a k * (1-total a)| := by rw [mul_sub,mul_one,hm]
      _ = _ := by rw [abs_mul,abs_of_nonneg (norm_nonneg ha k)]
  simp only [gap,he,tsum_mul_right]
  rw [show (∑' k, normalized a k) = 1 from norm_total h,one_mul]

theorem valuation_grid (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (first (law d c t)) (massGrid (qd d) d t)) atTop (𝓝 0) := by
  have hh := (valuation hd c).add ((grid_limit hd).const_sub 1).abs
  rw [sub_self,abs_zero,add_zero] at hh
  apply small_of_abs hh
  filter_upwards [grid_active hd,grid_floor hd] with t ht hg
  rw [abs_of_nonneg (gap_nonneg _ _),← remove_norm (grid_nn (tilt_qd hd).bias d t)
    (by linarith : 0 < total (massGrid (qd d) d t))]
  exact gap_triangle (first_sum (law_sum _ _ _)) (norm_sum ht) ht

end

end Collatz.HigherProfile
