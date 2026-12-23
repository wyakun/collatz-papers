module

public import Collatz.ShiftComparison.Region

/-!
# Geometric tails and the vanishing zeroth Gaussian layer
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d t : ℕ}

lemma split_zero {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    region 0 f = total f - first f 0 := by
  rw [region_shift hf,total,hf.tsum_prod,← hf.prod.sum_add_tsum_nat_add 1]
  simp only [sum_range_one,add_zero,first,add_sub_cancel_left]

lemma offset {f : ℕ × ℕ → ℝ} (hf : Summable f) (j : ℕ) (r : ℝ)
    (he : ∀ k h, f (k+1,h+j) = r * f (k+1,h)) :
    region j f = r * (total f - first f 0) := by
  rw [region_shift hf,← split_zero hf,region_shift hf]
  simp only [he,add_zero,tsum_mul_left]

lemma square_region (t : ℕ) :
    region 0 (prediction high t) =
      D₂ * (rho 2 slope / (1-rho 2 slope)) * (Z slope ^ phase t / (1-Z slope)) := by
  have he (k h : ℕ) : prediction high t (k+1,h+0) =
      rho 2 slope * prediction high t (k,h) := by
    rw [high_prediction,high_prediction,pow_succ,add_zero]
    ring
  rw [region_shift (prediction_sum high t)]
  simp_rw [he,tsum_mul_left]
  rw [← (prediction_sum high t).tsum_prod,high_total,div_eq_mul_inv _ (_*_),mul_inv]
  ring

open Fluctuations

lemma gaussian_zero (hd : 3 ≤ d) :
    Tendsto (fun t => massGrid (qd d) d t 0) atTop (𝓝 0) := by
  have hg := (fine (tilt_qd hd).bias (qd_lt_slope hd) (by omega : 0 < d)).grows
  apply small_of_abs (hg.const_div_atTop (√(2*π))⁻¹)
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  rw [abs_of_nonneg (grid_nn (tilt_qd hd).bias d t 0),massGrid,gaussian]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [phi]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

theorem model_zero (hd : 3 ≤ d) :
    Tendsto (fun t => first (model d high t) 0) atTop (𝓝 0) := by
  have hu (t : ℕ) : |total (right d high t)| ≤ (1-Z (qd d))⁻¹ := by
    rw [abs_of_nonneg (show 0 ≤ total (right d high t) from
      tsum_nonneg fun h => (right_range hd high t h).1)]
    exact right_upper hd _ _
  have hh := (gaussian_zero hd).const_mul (coeff d)
  rw [mul_zero] at hh
  apply (mul_bounded hh (Eventually.of_forall hu)).congr'
  filter_upwards with t
  simp only [first,model,tensor,tsum_mul_left,total]
  ring

lemma higher_region (hd : 3 ≤ d) (ht : Summable (massGrid (qd d) d t)) (j : ℕ) :
    region j (model d high t) = Z (qd d)^j *
      (total (model d high t) - first (model d high t) 0) := by
  apply offset (model_sum hd high ht)
  intro k h
  simp only [model,tensor,right,Reversal.restriction,pow_add]
  ring

end

end Collatz.ShiftComparison
