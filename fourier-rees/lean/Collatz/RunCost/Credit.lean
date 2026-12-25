module

public import Collatz.RunCost.Restart

/-!
# Summing over the two neighboring carries at a white point
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

/-- Value assigned to an unfinished black run, always in [1,2]. -/
def credit (g : ℕ) := 1 + 1 / (1+(g:ℝ))

lemma credit_ge (g : ℕ) : 1 ≤ credit g := le_add_of_nonneg_right (by positivity)

lemma credit_zero : credit 0 = 2 := by norm_num [credit]

lemma unit_power {r : ℝ} (hr : 12 ≤ r) : 1444 ≤ Real.exp r := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 12
  refine le_trans (b := Real.exp 12) ?_ (Real.exp_le_exp.mpr hr)
  rw [← Real.exp_nat_mul] at h'
  norm_num at h'
  linarith only [h']

lemma cost_exp {r : ℝ} (hr : 12 ≤ r) (g : ℕ) :
    1444*(1+(g:ℝ))^2 ≤ Real.exp (r*charge g) := by
  rw [charge,mul_add,mul_one,Real.exp_add]
  refine mul_le_mul (unit_power hr) ?_ (by positivity) (by positivity)
  have he : (1+(g:ℝ))^2 = Real.exp (2*Real.log (1+g)) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity),sq]
  rw [he,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by simp))

lemma difference (g : ℕ) :
    credit g - credit (g+1) = 1/((1+(g:ℝ))*(2+g)) := by
  unfold credit
  push_cast
  rw [show 1+((g:ℝ)+1)=2+g by ring]
  field_simp
  ring

theorem transition {r : ℝ} (hr : 12 ≤ r) (g : ℕ) :
    credit (g+1) + 361*(Real.exp (-r*charge g) * credit 0) ≤ credit g := by
  rw [credit_zero,neg_mul,Real.exp_neg,add_comm (credit (g+1)),← le_sub_iff_add_le,difference]
  rw [show (361:ℝ)*((Real.exp (r*charge g))⁻¹*2) =
      722/Real.exp (r*charge g) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [cost_exp hr g,Nat.cast_nonneg (α := ℝ) g,sq_nonneg (g:ℝ)]

end

end Collatz.RunCost
