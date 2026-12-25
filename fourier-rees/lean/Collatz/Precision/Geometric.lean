module

public import Collatz.SparseMoment.Main
public import Collatz.GapLaw.Average
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The two Rees tests on the product of geometric gap laws

Index the coordinates of the vector z from zero. The corresponding positive
gaps are z i + 1. The two events below are stated on these vectors, with the
same width for all admissible means, tolerances and positive lengths.
-/

@[expose] public section

namespace Collatz.Precision.Geometric

open Rees GapLaw Finset Classical

noncomputable section

/-- The actual valuations on the odd orbit, including the last one. -/
def Realizes {s : ℕ} (z : Fin s → ℕ) (x : ℕ) :=
  x%2=1 ∧ ∀ i : Fin s, (3*(U^[i.val] x)+1).factorization 2 = z i + 1

theorem least_start {s : ℕ} (hs : 0 < s) (z : Fin s → ℕ) :
    let x := (fromFailures hs z).initial s
    0 < x ∧ Realizes z x ∧ (∀ y, Realizes z y → x ≤ y) := by
  let G := fromFailures hs z
  have hz : G.E 0 = 0 := (read_encode hs z (Nat.zero_le s)).trans (list_zero z)
  have eqv (x : ℕ) : G.Prescribed s x ↔ Realizes z x := by
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h,fun i => (h' i.val i.isLt).trans (gaps hs z i)⟩
    rintro ⟨h,h'⟩
    exact ⟨h,fun i hi => (h' ⟨i,hi⟩).trans (gaps hs z ⟨i,hi⟩).symm⟩
  obtain ⟨ha,hb,_⟩ := Schedule.actual_pair hz hs
  have ho := ha.1
  exact ⟨by change 0 < G.initial s; omega, (eqv _).mp ha,fun y hy => hb y ((eqv y).mpr hy)⟩

/-- Sum of the gaps numbered i+1 through s in the paper. -/
def suffixLength {s : ℕ} (z : Fin s → ℕ) (i : ℕ) :=
  ∑ j ∈ Ico i s, if hj : j < s then z ⟨j,hj⟩ + 1 else 1

theorem suffix_eq {s : ℕ} (hs : 0 < s) (z : Fin s → ℕ) {i : ℕ} (hi : i ≤ s) :
    (fromFailures hs z).L s i = suffixLength z i := by
  rw [Schedule.L,fromFailures,read_encode hs z le_rfl,read_encode hs z hi]
  let f := fun j => if hj : j < s then z ⟨j,hj⟩ + 1 else 1
  change (∑ j ∈ range s, f j) - (∑ j ∈ range i, f j) = ∑ j ∈ Ico i s, f j
  rw [← sum_range_add_sum_Ico f hi,Nat.add_sub_cancel_left]

/-- The signed, unreduced test in (4.1.1) of Rees, formed directly from z. -/
def digitSum {s : ℕ} (z : Fin s → ℕ) (p : ℕ) : ℤ :=
  -(3:ℤ)^s * ∑ i ∈ range s, (∑ j ∈ range p,
    2^j * digit (i+1) (suffixLength z i+j) : ℕ)

theorem digitSum_eq {s : ℕ} (hs : 0 < s) (z : Fin s → ℕ) (p : ℕ) :
    digitSum z p = reesSum s p (fromFailures hs z) := by
  simp only [digitSum,reesSum,block,M,N,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [suffix_eq hs z (mem_range.mp hi).le]

/-- Corollary 8.2 with the product weights, a positive lower bound c on
the digit tolerance, and the two different events written out. -/
theorem push_forwards (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ μ : ℝ, 1+ε ≤ μ → ∀ s : ℕ, ∀ hs : 0 < s,
    ∀ p : ℕ, (p:ℝ) ≤ w*s →
    (∀ Y ⊆ range (2^p), ∃ m : ℝ,
       HasSum (fun z : Fin s → ℕ => (∏ i, μ⁻¹ * (1-μ⁻¹)^z i) *
        if U^[s] ((fromFailures hs z).initial s) % 2^p ∈ Y then 1 else 0) m ∧
       m ≤ 4*Y.card/(2:ℝ)^p) ∧
    (∀ b : ℕ, ∃ m : ℝ,
       HasSum (fun z : Fin s → ℕ => (∏ i, μ⁻¹ * (1-μ⁻¹)^z i) *
         if digitSum z p ≡ (b:ℤ) [ZMOD (2:ℤ)^p] then 1 else 0) m ∧
       ∀ c₁ : ℝ, c ≤ c₁ → |m-1/(2:ℝ)^p| ≤ c₁/(2:ℝ)^p) := by
  obtain ⟨w, hw, h⟩ := SparseMoment.rees lines logs he hc
  refine ⟨w,hw,?_⟩
  intro μ hm s hs p hp
  have hμ : 1 < μ := lt_of_lt_of_le (lt_add_of_pos_right _ he) hm
  obtain ⟨h₁,h₂⟩ := h s hs (.geometric μ) hm p hp
  constructor
  · intro Y hY
    refine ⟨prob hs (.geometric μ) (target s p Y),?_,?_⟩
    · apply (geometric_prob hs hμ (target s p Y)).congr_fun
      intro z
      by_cases e : U^[s] ((fromFailures hs z).initial s) % 2^p ∈ Y <;> simp [target, N, e]
    · simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₁ Y hY
  intro b
  refine ⟨prob hs (.geometric μ) (DigitTest s p b),?_,?_⟩
  · apply (geometric_prob hs hμ (DigitTest s p b)).congr_fun
    intro z
    simp only [DigitTest, digitSum_eq hs z, N, Nat.cast_pow, Nat.cast_ofNat]
  intro c₁ hc₁
  refine le_trans ?_ (div_le_div_of_nonneg_right hc₁ (by positivity))
  simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₂ b

end

end Collatz.Precision.Geometric
