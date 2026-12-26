module

public import Records.BandDigits

/-! Uniform control of all events on the duration and the two reserves after conditioning on a small cell. The normalizing counts are proved positive. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Rees

open Starts
variable {p n : ℕ} {D t w R : ℝ} {cs : ℕ → List Cut} {o : ℕ → Sides}

lemma base_all (p n : ℕ) (D t : ℝ) : baseCount n D t (every p) = mass D n t := by
  unfold baseCount mass
  apply sum_congr rfl
  intro S _
  unfold bare number
  congr 2
  funext x
  simp [readEnds,every]

lemma base_range (n : ℕ) (D t : ℝ) (A : Event p) :
    0 ≤ baseCount n D t A ∧ baseCount n D t A ≤ mass D n t := by
  constructor
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply sum_le_sum
  intro S _
  have mono (P Q : Bits S → Prop) (h : ∀ x, P x → Q x) : multiplicity P ≤ multiplicity Q :=
    card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hx).2⟩
  unfold bare number
  exact Nat.cast_le.mpr (mono _ _ fun _ hx => hx.1)

lemma Matched.cell (h : Matched n p D t w R cs o) (A : Event p) :
    |kept n D t cs o A - w * baseCount n D t A| ≤ R*err n*(w*mass D n t) := by
  rw [kept,baseCount,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h.bound A)

lemma Matched.total (h : Matched n p D t w R cs o) :
    |kept n D t cs o (every p) - w * mass D n t| ≤ R*err n*(w*mass D n t) := by
  simpa only [base_all] using h.cell (every p)

lemma normalization {a b x y W e : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hw : 0 < W) (hs : e ≤ 1/2)
    (hx : |x-W*a| ≤ e*(W*b)) (hy : |y-W*b| ≤ e*(W*b)) :
    0 < y ∧ |x/y - a/b| ≤ 4*e := by
  have hm : 0 < W*b := mul_pos hw hb
  have h₁ : W*b ≤ 2*y := by
    linarith only [(abs_le.mp hy).1,mul_le_mul_of_nonneg_right hs hm.le]
  have hp : 0 < y := by linarith only [hm,h₁]
  have he : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy) hm
  refine ⟨hp,?_⟩
  rw [show x/y-a/b = ((x-W*a)*b-(y-W*b)*a)/(y*b) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos hp hb),div_le_iff₀ (mul_pos hp hb)]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg ha]
  apply (add_le_add (mul_le_mul_of_nonneg_right hx hb.le)
    (mul_le_mul hy hab ha (mul_nonneg he hm.le))).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg he hb.le)]

theorem Matched.variation (h : Matched n p D t w R cs o) (A : Event p) :
    0 < kept n D t cs o (every p) ∧
    |kept n D t cs o A/kept n D t cs o (every p) -
      baseCount n D t A/mass D n t| ≤ 4*(R*err n) :=
  normalization (base_range n D t A).1 (base_range n D t A).2 h.pos h.width h.small
    (h.cell A) h.total

end Band

end
end Collatz.B2
