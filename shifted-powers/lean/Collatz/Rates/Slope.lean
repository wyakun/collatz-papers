module

public import Collatz.Rates.Words
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic threshold and the transition at degree three

Both strict comparisons with the slope are certified by integer powers.
The threshold is defined even at length zero.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

open Real

variable {d t j : ℕ}

noncomputable def slope := log 2 / log 3

lemma slope_lt_count (j t : ℕ) : (t:ℝ)*slope < j ↔ 2^t < (3:ℕ)^j := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  rw [slope,← mul_div_assoc,div_lt_iff₀ h3,← log_pow,← log_pow,
    log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem slope_bounds : 63/100 < slope ∧ slope < 2/3 := by
  have h1 := log_lt_log (x := (3:ℝ)^63) (y := (2:ℝ)^100) (by positivity) (by norm_num)
  have h2 := log_lt_log (x := (2:ℝ)^3) (y := (3:ℝ)^2) (by positivity) (by norm_num)
  rw [log_pow,log_pow] at h1 h2
  norm_num at h1 h2
  have h3 : 0 < log 3 := log_pos (by norm_num)
  unfold slope
  rw [lt_div_iff₀ h3,div_lt_iff₀ h3]
  constructor <;> linarith

lemma slope_bias : Bias slope :=
  ⟨by linarith [slope_bounds.1],by linarith [slope_bounds.2]⟩

/-- The first integer strictly above the line. -/
noncomputable def bar (t : ℕ) := ⌊(t:ℝ)*slope⌋₊ + 1

theorem bar_gt (t : ℕ) : (t:ℝ)*slope < bar t := by
  simpa only [bar,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((t:ℝ)*slope)

theorem bar_le (t : ℕ) : (bar t:ℝ) ≤ t*slope + 1 := by
  rw [bar,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le)) _

lemma bar_iff (t j : ℕ) : bar t ≤ j ↔ (t:ℝ)*slope < j :=
  Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le)

theorem high_iff (w : Bits t) : High w ↔ bar t ≤ count w :=
  (slope_lt_count _ _).symm.trans (bar_iff _ _).symm

theorem safe_iff (w : Bits t) :
    Safe w ↔ ∀ i, 0 < i → i ≤ t → (i:ℝ)*slope < ones w i := by
  simp only [Safe,slope_lt_count]

noncomputable def qd (d : ℕ) := (2:ℝ) ^ (1/(d:ℝ)-1)

lemma twice_qd (d : ℕ) : 2*qd d = (2:ℝ) ^ (1/(d:ℝ)) := by
  rw [qd,rpow_sub (by norm_num : (0:ℝ)<2),rpow_one]
  ring

theorem qd_equation (hd : 0 < d) : (2*qd d)^d = 2 := by
  rw [twice_qd,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    div_mul_cancel₀ _ (by positivity),rpow_one]

lemma qd_half (hd : 0 < d) : 1/2 < qd d := by
  have h : 1 < 2*qd d := by
    rw [twice_qd]
    exact one_lt_rpow (by norm_num) (by positivity)
  linarith

theorem qd_lt_slope (hd : 3 ≤ d) : qd d < slope := by
  by_contra! h
  have ha := slope_bounds.1
  have h1 : 1 ≤ 2*qd d := by linarith
  have h2 : ((2:ℝ)*(63/100))^3 ≤ (2*qd d)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hh := h2.trans (pow_le_pow_right₀ h1 hd)
  rw [qd_equation (by omega : 0 < d)] at hh
  norm_num at hh

theorem slope_lt_q2 : slope < qd 2 := by
  by_contra! h
  have h1 := qd_equation (show 0 < 2 by decide)
  have h2 := qd_half (show 0 < 2 by decide)
  nlinarith [slope_bounds.2]

end Collatz.Rates
