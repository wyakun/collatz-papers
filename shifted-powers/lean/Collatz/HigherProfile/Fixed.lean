module

public import Collatz.HigherProfile.Product

/-!
# An absolute error bound summable over endpoint excess
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

variable {d t : ℕ}

theorem column_limit (hd : 3 ≤ d) (c : Condition) (h : ℕ) :
    Tendsto (fun t => column d c t h) atTop (𝓝 0) := by
  have hq := tilt_qd hd
  have he := (Reversal.fixed_excess hq.bias (qd_lt_slope hd)
    (show 0 < d by omega) c h).const_mul (cost d (qd d)*Z (qd d)^h)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => column_nn _ _ _ _) ?_
  filter_upwards [remains (zeros d)] with t ht
  rw [column_eq hd c ht]
  exact mul_le_mul_of_nonneg_right (multiplier_bounds hd t h).2
    (tsum_nonneg fun _ => abs_nonneg _)

lemma model_nn (hd : 3 ≤ d) (c : Condition) (t k h : ℕ) : 0 ≤ model d c t (k,h) :=
  mul_nonneg (coeff_pos hd).le
    (mul_nonneg (grid_nn (tilt_qd hd).bias _ _ _) (right_range hd _ _ _).1)

lemma working_nn (d : ℕ) (c : Condition) (t k h : ℕ) : 0 ≤ working d c t (k,h) :=
  mul_nonneg (rescale_pos _ _).le (kept_bounds _ _ _ _).1

lemma working_column (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t) (h : ℕ) :
    (∑' k, working d c t (k,h)) ≤ cost d (qd d) * Z (qd d)^h * (1/(1-qd d)) := by
  simp only [working_cell hd c ht,tsum_mul_left]
  exact mul_le_mul (multiplier_bounds hd t h).2 (slice_total hd c ht h)
    (tsum_nonneg (slice_nn hd c t h)) ((multiplier_bounds hd t h).1.trans
      (multiplier_bounds hd t h).2)

lemma model_column (hd : 3 ≤ d) (c : Condition)
    (ht : total (massGrid (qd d) d t) ≤ 2) (h : ℕ) :
    (∑' k, model d c t (k,h)) ≤ coeff d * 2 * Z (qd d)^h := by
  simp only [model,tensor,tsum_mul_left,tsum_mul_right,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (coeff_pos hd).le)
    (right_range hd _ _ _).2 (right_range hd _ _ _).1
    (mul_nonneg (coeff_pos hd).le (by norm_num))

def cap (d : ℕ) := cost d (qd d) * (1/(1-qd d)) + coeff d * 2

lemma column_cap (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t)
    (hg : Summable (massGrid (qd d) d t)) (hv : total (massGrid (qd d) d t) ≤ 2)
    (h : ℕ) : column d c t h ≤ cap d * Z (qd d)^h := by
  have hw : Summable (fun k => working d c t (k,h)) :=
    (working_sum d c t).prod_symm.prod_factor h
  have hm : Summable (fun k => model d c t (k,h)) :=
    (model_sum hd c hg).prod_symm.prod_factor h
  apply ((hw.sub hm).abs.tsum_le_tsum (fun k => ?_) (hw.add hm)).trans
  · rw [hw.tsum_add hm]
    refine (add_le_add (working_column hd c ht h) (model_column hd c hv h)).trans_eq ?_
    unfold cap
    ring
  simpa only [abs_of_nonneg (working_nn d c t k h),abs_of_nonneg (model_nn hd c t k h)]
    using abs_sub (working d c t (k,h)) (model d c t (k,h))

end

end Collatz.HigherProfile
