module

public import Collatz.Exchange.Bernoulli

/-!
# Uniform deviation costs at deterministic cuts
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

/-- An exponential majorant for either sign of a deviation of size 4as. -/
def alarm (p a : ℝ) (s t : ℕ) {n : ℕ} (w : Bits n) :=
  exp (-(4*a^2*s)) * (exp (a*((ones w t:ℝ)-p*t)) + exp (-a*((ones w t:ℝ)-p*t)))

def quiet (p a : ℝ) (s t : ℕ) {n : ℕ} (w : Bits n) :=
  |(ones w t:ℝ)-p*t| ≤ 4*a*s

variable {n t s : ℕ} {p a : ℝ} {w : Bits n}

lemma alarm_nn (p a : ℝ) (s t : ℕ) (w : Bits n) :
    0 ≤ alarm p a s t w := by unfold alarm; positivity

lemma alarm_bad (ha : 0 < a) (h : ¬quiet p a s t w) :
    1 ≤ alarm p a s t w := by
  unfold quiet at h
  rw [not_le,lt_abs] at h
  rw [alarm,mul_add]
  rcases h with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_lt_mul_of_pos_left h ha]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← exp_add,one_le_exp_iff]
  linarith only [mul_lt_mul_of_pos_left h ha]

theorem alarm_mean (hp : Bias p) (ht : t ≤ n) (hs : p*n ≤ s)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    E p (fun w : Bits n => alarm p a s t w) ≤ 2*exp (-2*a^2*s) := by
  have h := centered_exp hp ht ha'
  have h' := centered_exp hp ht (show -a ≤ 1/2 by linarith)
  rw [neg_sq] at h'
  rw [show (fun w : Bits n => alarm p a s t w) =
    fun w => exp (-(4*a^2*s)) * (exp (a*((ones w t:ℝ)-p*t)) +
      exp (-a*((ones w t:ℝ)-p*t))) from rfl,E_mul,E_add]
  apply (mul_le_mul_of_nonneg_left (add_le_add h h') (exp_pos _).le).trans
  rw [← two_mul,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [exp_le_exp]
  have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ht) hp.1.le).trans hs
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]

end

end Collatz.Exchange
