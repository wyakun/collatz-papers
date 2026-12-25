module

public import Collatz.RealWindow.Growth

/-!
# Centering the future when the last level is missed
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n j : ℕ} {p z : ℝ} {P : Point}

lemma goal_bound (n : ℕ) : goal (12*n) ≤ 36*v n := by
  rw [goal]
  push_cast
  have hl : (n:ℝ) < v n := by exact_mod_cast v_large n
  nlinarith only [hl,mul_le_mul_of_nonneg_left log4_upper (Nat.cast_nonneg (α:=ℝ) n)]

lemma drift_bound (h : Good p z n P) (hz : 0 ≤ z) (hj : j ≤ depth n) :
    -(2*(v n:ℝ)) ≤ drift A B p*j := by
  have hl := mul_le_mul_of_nonneg_right B_upper (Nat.cast_nonneg (α:=ℝ) (v n))
  have he := h.scaled_drift hz
  rcases le_total 0 (drift A B p) with hv|hv
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  linarith only [mul_le_mul_of_nonpos_left (Nat.cast_le (α:=ℝ) |>.mpr hj) hv,hl,he]

lemma slow_below (h : Good p z n P) (hz : 0 ≤ z) {y : Future n} (hy : ¬Fast y)
    (j : ℕ) (hj : j ≤ depth n) :
    position A B y j - drift A B p*j < 40*v n := by
  have he : position A B y j < goal (12*n) := lt_of_not_ge (fun ht => hy ⟨j,hj,ht⟩)
  linarith only [goal_bound n,drift_bound h hz hj,he,v_real n]

lemma ratio_bound (n : ℕ) : (40*(v n:ℝ)+2*log 4) / √(depth n:ℝ) ≤ 46/(v n:ℝ) := by
  have hh : (v n:ℝ)^2 ≤ √(depth n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact depth_large _
  have hv := v_pos n
  have hd := depth_pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [v_real n,hh,mul_le_mul_of_nonneg_right log4_upper
    (Nat.cast_nonneg (α:=ℝ) (v n))]

end

end Collatz.RealWindow
