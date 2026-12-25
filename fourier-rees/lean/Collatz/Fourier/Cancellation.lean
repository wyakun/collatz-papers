module

public import Collatz.Fourier.Orbit

/-!
# Cancellation by any selected successes in a matching
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace Sample

variable {I J : Type*} (P : Sample I) (x : I → ℝ) (τ : J → I → I)

/-- The predicate ok may select only some of the successful pairs. -/
theorem cancel (S : Finset J) (ok : I → J → Prop) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2)
    (hτ : ∀ j ∈ S, P.Symmetry (τ j))
    (hf : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ i ∈ P.labels,
      half (x (τ k (τ j i))-x (τ j i)) = half (x (τ k i)-x i))
    (hs : ∀ i ∈ P.labels, ∀ j ∈ S, ok i j → ∀ k : ℤ, δ < |x (τ j i)-x i-k|) :
    ‖P.coefficient x‖ ≤ P.mean (fun i => Real.exp (-rate δ * hits S (ok i))) := by
  rw [← P.orbit_average x τ S hτ hf]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg (P.nonneg i hi)]
  exact mul_le_mul_of_nonneg_left
    (product_bound S (ok i) (fun j => x (τ j i)-x i) hd hu (hs i hi)) (P.nonneg i hi)

def uniform (A : Finset I) (hA : A.Nonempty) : Sample I where
  labels := A
  w _ := (A.card : ℝ)⁻¹
  nonneg _ _ := by positivity
  mass := by
    have hn := card_pos.mpr hA
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

end Sample

end

end Collatz.Fourier
