module

public import Collatz.Fourier.Cosine

/-!
# Averaging by successive involutions
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace Sample

variable {I J : Type*} (P : Sample I)

structure Symmetry (τ : I → I) : Prop where
  closed : ∀ i ∈ P.labels, τ i ∈ P.labels
  involution : ∀ i ∈ P.labels, τ (τ i) = i
  invariant : ∀ i ∈ P.labels, P.w (τ i) = P.w i

lemma symmetrize (x : I → ℝ) (g : I → ℂ) {τ : I → I}
    (hτ : P.Symmetry τ) (hg : ∀ i ∈ P.labels, g (τ i) = g i) :
    (∑ i ∈ P.labels, (P.w i:ℂ) * phase (x i) * (half (x (τ i) - x i) * g i)) =
      ∑ i ∈ P.labels, (P.w i:ℂ) * phase (x i) * g i := by
  have he : (∑ i ∈ P.labels, (P.w i:ℂ) * phase (x (τ i)) * g i) =
      ∑ i ∈ P.labels, (P.w i:ℂ) * phase (x i) * g i :=
    sum_nbij' τ τ hτ.closed hτ.closed hτ.involution hτ.involution
      (fun i hi => by rw [hτ.invariant i hi,hg i hi])
  calc
    _ = ∑ i ∈ P.labels, ((P.w i:ℂ) * phase (x i) * g i +
          (P.w i:ℂ) * phase (x (τ i)) * g i) * (2:ℂ)⁻¹ := by
      apply sum_congr rfl
      intro i hi
      rw [mul_assoc (P.w i:ℂ),← mul_assoc (phase _),half_apply]
      ring
    _ = _ := by
      rw [← sum_mul,sum_add_distrib,he]
      ring

variable (x : I → ℝ) (τ : J → I → I)

def multiplier (S : Finset J) (i : I) := ∏ j ∈ S, half (x (τ j i) - x i)

/-- The factors indexed by k must be unchanged under turning j.
No freeness of the action is required. -/
theorem orbit_average (S : Finset J) (hτ : ∀ j ∈ S, P.Symmetry (τ j))
    (hf : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ i ∈ P.labels,
      half (x (τ k (τ j i))-x (τ j i)) = half (x (τ k i)-x i)) :
    (∑ i ∈ P.labels, (P.w i:ℂ) * phase (x i) * multiplier x τ S i) =
      P.coefficient x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coefficient,multiplier]
  | @insert j S hj ih =>
    have hsub : S ⊆ insert j S := subset_insert _ _
    have hh (i : I) : multiplier x τ (insert j S) i =
        half (x (τ j i)-x i) * multiplier x τ S i := prod_insert hj
    simp_rw [hh]
    rw [P.symmetrize x _ (hτ _ (mem_insert_self j S))]
    · exact ih (fun _ hk => hτ _ (hsub hk))
        (fun _ hk _ hl => hf _ (hsub hk) _ (hsub hl))
    intro i hi
    exact prod_congr rfl (fun k hk => hf j (mem_insert_self j S) k (hsub hk)
      (fun he => hj (he.symm ▸ hk)) i hi)

end Sample

end

end Collatz.Fourier
