module

public import Collatz.MarkSpacing.Exponents

/-!
# Resolving logarithmic height in the final interval
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {C p z : ℝ} {n : ℕ} {P R : Point}

lemma diff_exp {x y : ℝ} (h : 0 ≤ y) (hl : y ≤ x) :
    x-y ≤ exp x - exp y := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at he
  nlinarith [one_le_exp_iff.mpr h]

lemma abs_diff_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y| ≤ |exp x - exp y| := by
  rcases le_total y x with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (diff_exp hy hl).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (exp x),abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (diff_exp hx hl).trans (le_abs_self _)

lemma Good.amp_distance (h : Good p z n P) (h' : Good p z n R) :
    δ * |value P-value R| ≤ |amp z P-amp z R| := by
  have he := abs_diff_exp (sub_nonneg.mpr h.above.le) (sub_nonneg.mpr h'.above.le)
  rw [sub_sub_sub_cancel_right] at he
  rw [amp,amp,← mul_sub,abs_mul,abs_of_pos Precision.δ_pos]
  exact mul_le_mul_of_nonneg_left he Precision.δ_pos.le

end

end Collatz.MarkSpacing
