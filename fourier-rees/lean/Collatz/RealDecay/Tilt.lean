module

public import Collatz.RealGrid.Horizon

/-!
# Testing an atypical prefix at the scale of a real crossing
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

def tilt (n : ℕ) := 1/(depth n:ℝ)

lemma tilt_pos (n : ℕ) : 0 < tilt n := by
  have := depth_pos n
  unfold tilt
  positivity

lemma tilt_small {n : ℕ} (hm : 2 ≤ base n) : tilt n ≤ 1/2 := by
  have h : 2 ≤ depth n := by
    unfold base at hm
    by_contra! hl
    have he := Nat.pow_le_pow_left (by omega : depth n ≤ 1) 2
    exact (show ¬(2:ℕ) ≤ 1^2 by decide) (hm.trans he)
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

lemma tilt_width (n : ℕ) : tilt n * width n = v n := by
  have hd := depth_pos n
  rw [tilt,width]
  field_simp

def shock (p : ℝ) (n t : ℕ) {N : ℕ} (x : Bits N) := exp (-(v n:ℝ)) *
  (exp (tilt n*((ones x (2*t):ℝ)-p*(2*t:ℕ))) +
   exp (-(tilt n)*((ones x (2*t):ℝ)-p*(2*t:ℕ))))

lemma shock_nn (p : ℝ) (n t : ℕ) {N : ℕ} (x : Bits N) : 0 ≤ shock p n t x := by
  unfold shock
  positivity

lemma shock_bad {N n t : ℕ} {p : ℝ} {x : Bits N}
    (hw : ¬ |(ones x (2*t):ℝ)-2*p*t| ≤ width n) :
    1 ≤ shock p n t x := by
  rw [not_le,lt_abs] at hw
  rw [shock,mul_add]
  push_cast
  rcases hw with hw|hw
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_lt_mul_of_pos_left hw (tilt_pos n),tilt_width n]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← exp_add,one_le_exp_iff]
  linarith only [mul_lt_mul_of_pos_left hw (tilt_pos n),tilt_width n]

end

end Collatz.RealDecay
