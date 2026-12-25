module

public import Collatz.Fourier.Intervals

/-!
# A relative discrepancy estimate for short intervals
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace Sample

variable {I : Type*} (P : Sample I) (y : I → ℝ) (p : I → Prop)
    {F : ℕ} {a u d η : ℝ}

lemma majorant (hF : 0 < F) (hη : 0 < η)
    (hit : ∀ i ∈ P.labels, p i → a-d ≤ y i ∧ y i ≤ a+u+d) :
    P.prob p ≤ P.mean (fun i => initial F (outer F u d η) (y i + (-a+(d+η)))) +
      loss F η := by
  classical
  conv_rhs => rhs; rw [← P.mean_const (loss F η)]
  rw [← mean_add,prob]
  apply P.mean_mono
  intro i hi
  by_cases h : p i
  · rw [ite_eq_left h]
    exact in_interval hF hη (hit i hi h).1 (hit i hi h).2
  rw [ite_eq_right h]
  exact add_nonneg (initial_nonneg _ _ _) (loss_nonneg _ _)

lemma minorant (hF : 0 < F) (hη : 0 < η) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (miss : ∀ i ∈ P.labels, ¬p i →
      a+u-1-d ≤ y i ∧ y i ≤ a+1+d ∧ (y i ≤ a+d ∨ a+u-d ≤ y i)) :
    P.mean (fun i => initial F (inner F u d η) (y i + (-a-(d+η)))) ≤
      P.prob p + loss F η := by
  classical
  conv_rhs => rhs; rw [← P.mean_const (loss F η)]
  rw [prob,← mean_add]
  apply P.mean_mono
  intro i hi
  by_cases h : p i
  · rw [ite_eq_left h]
    have hl : inner F u d η ≤ F := Nat.cast_le (α := ℝ) |>.mp
      ((inner_le hη hd hu).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu'))
    refine (initial_mono hl _ _).trans ?_
    rw [initial,total hF]
    exact le_add_of_nonneg_right (loss_nonneg _ _)
  rw [ite_eq_right h,zero_add]
  obtain ⟨h₁,h₂,he⟩ := miss i hi h
  exact out_interval hF hη hd hu' h₁ h₂ he

/-- A finite error bound, also valid for point tests and varying endpoint choices. -/
theorem discrepancy (hF : 0 < F) (hη : 0 < η) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : a+u ≤ 1)
    (x : I → ℝ) (hx : ∀ i ∈ P.labels, 0 ≤ x i ∧ x i ≤ 1 ∧ |y i - x i| ≤ d)
    (hin : ∀ i ∈ P.labels, a < x i → x i < a+u → p i)
    (hout : ∀ i ∈ P.labels, p i → a ≤ x i ∧ x i ≤ a+u) :
    |P.prob p - u| ≤ u*P.error y F + (2*(d+η)+1/F)*(1+P.error y F) + loss F η := by
  have hp : (0:ℝ) < F := by exact_mod_cast hF
  have he := P.error_nonneg y F
  have h₀ : 0 ≤ 2*(d+η)+1/(F:ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · have h := P.minorant y p (a := a) hF hη hd hu (by linarith) (by
      intro i hi hm
      obtain ⟨h₁,h₂,h₃⟩ := hx i hi
      obtain ⟨hl,hr⟩ := abs_le.mp h₃
      refine ⟨by linarith,by linarith,?_⟩
      by_cases hh : a < x i
      · right
        have := le_of_not_gt (fun e => hm (hin i hi hh e))
        linarith
      left
      linarith)
    have hc := (abs_le.mp (P.initial_error y hF (inner F u d η) (-a-(d+η)))).1
    have hl := inner_lower hF u d η
    have hr := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (inner_le hη hd hu)) he
    linarith only [h,hc,hl,hr,mul_nonneg h₀ he]
  have h := P.majorant y p (a := a) (d := d) (u := u) hF hη (by
    intro i hi hm
    obtain ⟨hl,hr⟩ := abs_le.mp (hx i hi).2.2
    obtain ⟨h₁,h₂⟩ := hout i hi hm
    constructor <;> linarith)
  have hc := (abs_le.mp (P.initial_error y hF (outer F u d η) (-a+(d+η)))).2
  have hr := mul_le_mul_of_nonneg_right (outer_bound hF hη hd hu) (add_nonneg zero_le_one he)
  linarith only [h,hc,hr]

end Sample

end

end Collatz.Fourier
