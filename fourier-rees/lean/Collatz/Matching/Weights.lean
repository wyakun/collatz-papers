module

public import Collatz.Matching.Fibres

/-!
# Invariant observations and bounded weights

The weight may depend on the frequency as well as the observation.
Renormalizing by the mass of a selected event costs its reciprocal.
-/

@[expose] public section

namespace Collatz.Matching.Fibres

open Finset Fourier Rees Classical

noncomputable section

variable {α : Type*} [DecidableEq α] {s d : ℕ} {J : Finset ℕ} {g : Word → α}

/-- An observation given only on the support can be made globally invariant. -/
def restricted (s d : ℕ) (g : Word → α) (W : Word) : Option α :=
  if W ∈ words s d then some (g W) else none

omit [DecidableEq α] in
theorem restrict_stable (hm : DisjointPairs d J)
    (hg : ∀ j ∈ J, ∀ W ∈ words s d, g (turn j W) = g W) :
    Stable J (restricted s d g) := by
  intro j hj W
  by_cases hw : W ∈ words s d
  · simp only [restricted,kept (hm.1 j hj) hw,hw,hg j hj W hw,ite_true]
  have he : turn j W ∉ words s d := fun hh =>
    hw (by simpa only [turn_turn] using kept (hm.1 j hj) hh)
  simp only [restricted,ite_eq_right hw,ite_eq_right he]

theorem weighted (g : Word → α) (x : Cell s d g → Word → ℝ)
    (F : ℕ) (w : ℤ → Cell s d g → ℂ)
    (hw : ∀ k ∈ band F, ∀ t, ‖w k t‖ ≤ 1) :
    (∑ k ∈ band F, ‖∑ t : Cell s d g,
      (mass g t:ℂ) * w k t * (law g t).transform (x t) k‖) ≤
      ∑ t : Cell s d g, mass g t * (law g t).error (x t) F := by
  simp only [Sample.error,mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_le_sum
  intro k hk
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t _
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (mass_nonneg g t)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mass_nonneg g t) (hw k hk t)) (norm_nonneg _)

/-- Applications with adapted intervals use the same relative error
after division by the length on each fibre. -/
theorem weighted_relative (g : Word → α) (e P w a : Cell s d g → ℝ)
    (ha : ∀ t, |a t| ≤ 1) (hw : ∀ t, 0 < w t)
    (hp : ∀ t, |P t - w t| ≤ w t * e t) :
    |∑ t : Cell s d g, mass g t * a t * (P t / w t - 1)| ≤
      ∑ t : Cell s d g, mass g t * e t := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  have h : |P t / w t - 1| ≤ e t := by
    rw [div_sub_one (hw t).ne',abs_div,abs_of_pos (hw t),div_le_iff₀ (hw t),mul_comm]
    exact hp t
  rw [abs_mul,abs_mul,abs_of_nonneg (mass_nonneg g t)]
  exact mul_le_mul (mul_le_of_le_one_right (mass_nonneg g t) (ha t))
    h (abs_nonneg _) (mass_nonneg g t)

end

end Collatz.Matching.Fibres
