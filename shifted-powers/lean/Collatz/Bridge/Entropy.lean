module

public import Collatz.Bridge.Binomial

/-!
# Two elementary estimates for the exponential factor

The linear terms cancel. The error in the logarithm is bounded by
the square of the displacement divided by the variance of the sum.
-/

@[expose] public section

namespace Collatz.Bridge

open Rates Real

variable {q : ℝ} {n k l : ℕ}

lemma log_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (1-a/b) ≤ a * log (b/a) ∧ a * log (b/a) ≤ b-a := by
  have hp := div_pos hb ha
  constructor
  · apply mul_le_mul_of_nonneg_left _ ha.le
    simpa only [inv_div] using one_sub_inv_le_log_of_pos hp
  · apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) ha.le).trans_eq
    rw [mul_sub,mul_one,mul_div_cancel₀ _ ha.ne']

lemma tilt_pos (hq : Bias q) (h : k+l=n) (hk : 0 < k) (hl : 0 < l) :
    0 < tilt q n k l := by
  have hn : 0 < n := by omega
  have h₁ := hq.1
  have h₂ := hq.compl.1
  unfold tilt
  positivity

lemma tilt_log (hq : Bias q) (h : k+l=n) (hk : 0 < k) (hl : 0 < l) :
    -((k:ℝ)-n*q)^2 / (n * varBit q) ≤ log (tilt q n k l) ∧ log (tilt q n k l) ≤ 0 := by
  have hn : 0 < n := by omega
  have h₁ := hq.1
  have h₂ := hq.compl.1
  have hsum : (k:ℝ) + l = n := by exact_mod_cast h
  have h₃ := log_factor (a := (k:ℝ)) (b := n*q) (by positivity) (by positivity)
  have h₄ := log_factor (a := (l:ℝ)) (b := n*(1-q)) (by positivity) (by positivity)
  rw [tilt,log_mul (by positivity) (by positivity),log_pow,log_pow]
  constructor
  · apply le_trans _ (add_le_add h₃.1 h₄.1)
    apply le_of_eq
    rw [show (l:ℝ) = n-(k:ℝ) by linarith,varBit]
    field_simp
    ring
  · linarith [h₃.2,h₄.2]

lemma tilt_bound (hq : Bias q) (h : k+l=n) (hk : 0 < k) (hl : 0 < l)
    {A : ℝ} (ha : |(k:ℝ)-n*q| ≤ A) :
    exp ((-A^2 / varBit q) / n) ≤ tilt q n k l ∧ tilt q n k l ≤ 1 := by
  obtain ⟨hb,ht⟩ := tilt_log hq h hk hl
  have he := exp_log (tilt_pos hq h hk hl)
  constructor
  · apply le_trans _ he.le
    apply exp_le_exp.mpr
    apply le_trans _ hb
    rw [div_div, mul_comm (varBit q)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (varBit_pos hq).le)
    exact neg_le_neg (by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2)
  · exact he.ge.trans (exp_le_one_iff.mpr ht)

end Collatz.Bridge
