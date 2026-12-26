module

public import Records.ClockChoice

/-! One positive precision exponent covers irregular blocks, reserves and shifts which cross a macroscopic part of a window. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

open GapLaw (radius radius_eq loss)

variable {δ α κ C D c w : ℝ} {n p f : ℕ} {cs : List Cut}

def cap (δ : ℝ) := min (δ/3600) (-log decay * δ) / log 2

lemma cap_pos (hd : 0 < δ) : 0 < cap δ := by
  have hx := neg_pos.mpr (log_neg decay_bounds.1 decay_bounds.2)
  exact div_pos (lt_min (by positivity) (by positivity)) (log_pos (by norm_num))

lemma cap_bound (hw : 1/radius (cap δ) n ≤ w) :
    exp (-(δ/3600)*n) ≤ w ∧ exp (log decay * (δ*n)) ≤ w := by
  rw [radius_eq,rpow_def_of_pos (by norm_num : (0:ℝ)<2),one_div,← exp_neg] at hw
  have he : log 2*(cap δ*n) = min (δ/3600) (-log decay * δ)*n := by
    unfold cap
    have := log_pos (by norm_num : (1:ℝ)<2)
    field_simp
  rw [he] at hw
  have hh := min_le_left (δ/3600) (-log decay*δ)
  have ht := min_le_right (δ/3600) (-log decay*δ)
  constructor
  · exact le_trans (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)])) hw
  exact le_trans (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)])) hw

lemma covered_gap (hw : 1/radius (cap δ) n ≤ w) (hf : δ*n ≤ f) : decay^f ≤ w := by
  apply le_trans _ (cap_bound hw).2
  rw [← exp_log (pow_pos decay_bounds.1 _),log_pow,exp_le_exp,mul_comm (log decay)]
  exact mul_le_mul_of_nonpos_right hf (log_neg decay_bounds.1 decay_bounds.2).le

lemma tails (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    (∀ p : ℕ, δ*n ≤ p → rare p ≤ unit n) ∧
    ∀ w : ℝ, 1/radius (cap δ) n ≤ w → small δ n ≤ w * unit n := by
  have hh := (poly_const (by norm_num : (0:ℝ) ≤ 2)).fast (show 0 < δ/3600 by positivity) 0
  filter_upwards [hh] with n h
  simp only [pow_zero,div_one] at h
  constructor
  · intro p hp
    apply le_trans _ h
    unfold rare
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    linarith only [hp,Nat.cast_nonneg (α := ℝ) p]
  intro w hw
  apply le_trans _ (mul_le_mul (cap_bound hw).1 h (by positivity) ((exp_pos _).le.trans (cap_bound hw).1))
  rw [mul_left_comm,← exp_add,small]
  exact le_of_eq (by ring_nf)

lemma loss_unit (hn : 0 < n) : loss 8 n ≤ unit n := by
  rw [loss,rpow_def_of_pos (by positivity),one_div,← exp_neg,unit,x,exp_le_exp]
  linarith only [log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]

lemma number (hα : 0 < α) (hn : 0 < n) {S : ℕ}
    (ht : cs.length*(α*n) ≤ (S:ℝ)) (hs : (S:ℝ) ≤ 3*n) : cs.length ≤ ⌈3/α⌉₊ := by
  have hh : (cs.length:ℝ)*α ≤ 3 := (mul_le_mul_iff_left₀
    (show (0:ℝ)<n by positivity)).mp (by rw [mul_assoc]; exact ht.trans hs)
  exact_mod_cast ((le_div_iff₀ hα).mpr hh).trans (Nat.le_ceil _)
end Scale

end
end Collatz.B2
