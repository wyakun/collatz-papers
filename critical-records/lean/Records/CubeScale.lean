module

public import Records.GrowthBound

/-! Balancing the height alarm and the equal-bit run at the scale n to the power two thirds. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

def root (n : ℕ) := (n:ℝ)^((1:ℝ)/3)
def tiltAt (c y : ℝ) := c/y
def lengthAt (c y : ℝ) := ⌈20*c*y^2⌉₊

lemma root_pow (n : ℕ) : root n ^ 3 = n := by
  rw [root,← rpow_mul_natCast (by positivity)]
  norm_num

lemma root_large (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ root n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max A 0 ^ 3))]
    with n hn
  apply (le_max_left A 0).trans
  apply (pow_le_pow_iff_left₀ (le_max_right A 0) (by unfold root; positivity) (by decide : 3 ≠ 0)).mp
  rwa [root_pow]

lemma log_root {c F : ℝ} (hc : 0 < c) (hF : 0 < F) :
    ∀ᶠ n : ℕ in atTop, F*x n ≤ c*root n := by
  filter_upwards [log_small (pow_pos hc 3) (F^3) 3,x_large 1,root_large 1]
    with n h ht hy
  have hx := zero_lt_one.trans_le ht
  have hr := zero_lt_one.trans_le hy
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rwa [mul_pow,mul_pow,root_pow]

variable {c δ y F : ℝ} {n S l L : ℕ} {B : ℝ}

lemma many_trials (hc : 0 < c) (he : 100*c=δ) (hy : 1 ≤ y) (ht : 1 ≤ c*y)
    (hn : y^3=n) : (⌈y⌉₊:ℝ)*lengthAt c y ≤ δ*n := by
  have hp := zero_lt_one.trans_le hy
  have hq : (⌈y⌉₊:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)
  have hb : (lengthAt c y:ℝ) ≤ 21*c*y^2 := by
    have hh := mul_le_mul ht hy zero_le_one (mul_pos hc hp).le
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*c*y^2)).le.trans (by linarith only [hh])
  apply (mul_le_mul hq hb (Nat.cast_nonneg _) (by positivity)).trans
  rw [← he,← hn]
  linarith only [show 0 < c*y^3 by positivity]

lemma strong_diag (hc : 0 < c) (hy : 1 ≤ y) (ht : 1 ≤ c*y)
    (hn : y^3=n) (hl : l ≤ n) (hw : peakBudget S B + 2^L*exp B/3 ≤ exp F)
    (hf : F ≤ log 2*y) :
    exp (4*tiltAt c y*l*log 3) * (peakBudget S B + 2^L*exp B/3) < 2^lengthAt c y := by
  have hp := zero_lt_one.trans_le hy
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have h₂₃ : log 3 ≤ 2*log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤2^2 by norm_num)
    rwa [log_pow,Nat.cast_ofNat] at hh
  apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans_lt
  rw [← exp_add,← exp_log (by positivity : (0:ℝ)<2^lengthAt c y),log_pow,exp_lt_exp]
  have hl' : tiltAt c y*l ≤ c*y^2 := by
    apply (mul_le_mul_of_nonneg_left (show (l:ℝ) ≤ n by exact_mod_cast hl)
      (by unfold tiltAt; positivity : 0 ≤ tiltAt c y)).trans
    rw [← hn,tiltAt]
    exact le_of_eq (by field_simp)
  have hu := mul_le_mul hl' h₂₃ h₃.le (by positivity)
  have hv := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*c*y^2)) h₂.le
  unfold lengthAt
  linarith only [hu,hv,hf,mul_le_mul_of_nonneg_right ht (mul_pos hp h₂).le,mul_pos hp h₂]

lemma alarm_drop (hc : 0 < c) (hy : 0 < y) (hn : y^3=n) (hl : δ*n ≤ l) :
    -2*(tiltAt c y)^2*l ≤ -2*c^2*δ*y := by
  rw [← hn] at hl
  unfold tiltAt
  field_simp
  nlinarith only [hl]
end Scale

end
end Collatz.B2
