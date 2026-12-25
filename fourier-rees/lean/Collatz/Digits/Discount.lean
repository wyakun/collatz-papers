module

public import Collatz.Digits.Turn

/-!
# Separated fractions cannot both miss
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

open Classical

variable {δ q x : ℝ} {c z : ℕ}

lemma turn_success (hd : δ < 1/12) (hc : 0 < c) (hc' : c ≤ 3) (hz : ¬ c ∣ z) (x : ℝ) :
    success δ x ∨ success δ (x+(z:ℝ)/c) := by
  unfold success
  by_contra! h
  have h₁ := abs_le.mp h.1
  have h₂ := abs_le.mp h.2
  let a := round (x+(z:ℝ)/c) - round x
  have hg : |(z:ℝ)/c - a| < 1/3 := by
    rw [abs_lt]
    unfold a
    rw [Int.cast_sub]
    constructor <;> linarith
  have hc₁ : 0 < (c:ℝ) := by positivity
  have hc₂ : (c:ℝ) ≤ 3 := by exact_mod_cast hc'
  have he : (z:ℤ) - a*c = 0 := by
    have hi : |(((z:ℤ)-a*c:ℤ):ℝ)| < 1 := by
      push_cast
      rw [show (z:ℝ)-a*c=((z:ℝ)/c-(a:ℝ))*c by field_simp,abs_mul,abs_of_pos hc₁]
      exact (mul_lt_mul_of_pos_right hg hc₁).trans_le (by linarith)
    have hi' : |(z:ℤ) - a*c| < 1 := by exact_mod_cast hi
    rw [abs_lt] at hi'
    omega
  apply hz
  exact Int.natCast_dvd_natCast.mp ⟨a,(sub_eq_zero.mp he).trans (mul_comm _ _)⟩

def discount (δ q x : ℝ) := if success δ x then q else 1

lemma discount_nonneg (hq : 0 ≤ q) (δ x : ℝ) : 0 ≤ discount δ q x := by
  unfold discount
  split <;> linarith

lemma same_discount (δ q x : ℝ) (n : ℕ) : discount δ q (x+n) = discount δ q x := by
  simp only [discount,translated]

lemma discount_pair (hd : δ < 1/12) (hc : 0 < c) (hc' : c ≤ 3)
    (hz : ¬ c ∣ z) (hq : q ≤ 1) :
    discount δ q x + discount δ q (x+(z:ℝ)/c) ≤ 1+q := by
  have he := turn_success hd hc hc' hz x
  unfold discount
  split <;> split <;> first | linarith | tauto

end

end Collatz.Digits
