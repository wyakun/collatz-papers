module

public import Collatz.Opportunities.Convexity

/-!
# A bounded potential for the sparse case
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Rees Precision

def x (i l : ℕ) : ℝ :=
  if 29 ≤ i then |(deltaW i l:ℝ)| / M i else 0

variable {i l : ℕ}

theorem x_bounds (i l : ℕ) : 0 ≤ x i l ∧ x i l ≤ 1/2 := by
  by_cases h : 29 ≤ i
  · rw [x,ite_eq_left h]
    have he : 2 * |(deltaW i l:ℝ)| < M i := by exact_mod_cast W_balanced i l
    exact ⟨div_nonneg (abs_nonneg _) (M_real i).le,
      (div_le_div_iff₀ (M_real i) (by norm_num)).mpr (by linarith only [he])⟩
  simp [x,h]

lemma white (h : δ < x i l) : 29 ≤ i ∧ (M i:ℤ) < 100000 * |deltaW i l| := by
  by_cases hi : 29 ≤ i
  · rw [x,ite_eq_left hi,δ,div_lt_div_iff₀ (by norm_num) (M_real i)] at h
    refine ⟨hi,?_⟩
    have he : (M i:ℝ) < 100000 * |(deltaW i l:ℝ)| := by linarith only [h]
    exact_mod_cast he
  simp [x,hi] at h
  exact (not_lt.mpr δ_pos.le h).elim

lemma half_step (he : (2:ℤ) ∣ deltaW i l) : x i (l+1) ≤ x i l / 2 := by
  by_cases hi : 29 ≤ i
  · rw [x,ite_eq_left hi,x,ite_eq_left hi]
    have h : 2 * |(deltaW i (l+1):ℝ)| ≤ |(deltaW i l:ℝ)| :=
      by exact_mod_cast even_step (by omega : 0 < i) le_rfl he
    have := M_real i
    field_simp
    linarith only [h]
  simp [x,hi]

lemma triple_step (he : (2:ℤ) ∣ deltaW i l) : x (i-1) (l+1) ≤ 3 * x i l / 2 := by
  by_cases hi : 29 ≤ i-1
  · have hl : 29 ≤ i := by omega
    have h : 2 * |(deltaW (i-1) (l+1):ℝ)| ≤ |(deltaW i l:ℝ)| :=
      by exact_mod_cast even_step (by omega : 0 < i-1) (by omega) he
    have hh : M i = M (i-1)*3 := by
      rw [show M (i-1)*3 = M (i-1+1) from (M_add _ 1).symm, Nat.sub_add_cancel (by omega)]
    rw [x,ite_eq_left hi,x,ite_eq_left hl,hh,Nat.cast_mul,Nat.cast_ofNat]
    have := M_real (i-1)
    field_simp
    linarith only [h]
  rw [x,ite_eq_right hi]
  exact div_nonneg (mul_nonneg (by norm_num) (x_bounds _ _).1) (by norm_num)

end

end Collatz.Opportunities
