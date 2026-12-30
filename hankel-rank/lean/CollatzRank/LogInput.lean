module

public import CollatzRank.CycleLog

/-! Optional input. This file is downstream of every estimate with
explicit numerical thresholds. Only the asymptotic polynomial improvement
uses the following proposition as a hypothesis. -/

@[expose] public section
namespace CollatzRank

open Real
noncomputable section

/-- Bondareva, Luchin and Salikhov, Theorem 1, p. 18.
https://www.mathnet.ru/eng/cheb619
The statement is given for large heights without specifying a threshold. -/
def BLS : Prop :=
  ∃ H₀ : ℕ, ∀ a b c : ℤ, H₀ < max a.natAbs b.natAbs →
    ((max a.natAbs b.natAbs : ℕ) : ℝ)^(-(4.116201:ℝ)) < |a*log 2 + b*log 3 + c|

theorem weighted_polynomial (sep : BLS) :
    ∃ H₀ : ℕ, ∀ {x : ℤ} {a p m : ℕ}, 0 < x → FirstReturn x a p →
      H₀ < m → p ∣ cycleEvens x a p * m → (p:ℝ) < 40 * (m:ℝ)^(5.116201:ℝ) := by
  obtain ⟨H,h⟩ := sep
  refine ⟨H,?_⟩
  intro x a p m hx hf hm hd
  have hm₀ : 0 < m := by omega
  obtain ⟨j,hj,_,hl,hu⟩ := weighted_log_gap hx hf hm₀ hd
  have he : max (m:ℤ).natAbs (-(j:ℤ)).natAbs = m := by simp [max_eq_left hj]
  have hh := h m (-j) 0 (by rwa [he])
  rw [he,Int.cast_zero,add_zero,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,
    neg_mul,← sub_eq_add_neg,abs_of_pos hl,rpow_neg (by positivity)] at hh
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hf.pos
  have hh' := (mul_lt_mul_of_pos_left hh hp₀).trans_le hu
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)] at hh'
  rw [show (5.116201:ℝ) = 1 + 4.116201 by norm_num,
    rpow_add (by positivity),rpow_one,← mul_assoc]
  exact hh'

end
end CollatzRank
