module

public import Collatz.Moment.Packing

/-!
# Averaging the segment bounds and paying for exceptional totals
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {I J K : Type*} {L : ℝ}

/-- Conditional expectations are indexed by i. On excluded outcomes
we need only the trivial bound one. -/
theorem aggregate (P : Sample I) (B : Finset K) (D : Finset J) (hd : D.Nonempty)
    (bad : I → Prop) (z : K → I → ℝ) (f : I → J → K → ℝ) (hL : 0 ≤ L)
    (he : ∀ i ∈ P.labels, bad i → ∀ k ∈ B, z k i ≤ 1)
    (hf : ∀ i ∈ P.labels, ¬ bad i → ∀ j ∈ D, ∀ k ∈ B, 0 ≤ f i j k)
    (hx : ∀ i ∈ P.labels, ¬ bad i → ∀ k ∈ B, z k i ≤ ∏ j ∈ D, f i j k)
    (hc : ∀ i ∈ P.labels, ¬ bad i → ∀ j ∈ D, ∑ k ∈ B, (f i j k)^(D.card:ℝ) ≤ L) :
    ∑ k ∈ B, P.mean (z k) ≤ L + B.card*P.prob bad := by
  classical
  rw [expectation_sum,Sample.prob,mul_mean]
  conv_rhs => lhs; rw [← P.mean_const L]
  rw [← Sample.mean_add]
  apply P.mean_mono
  intro i hi
  by_cases h : bad i
  · rw [ite_eq_left h,mul_one]
    have h' := sum_le_sum (he i hi h)
    rw [sum_const,nsmul_eq_mul,mul_one] at h'
    exact h'.trans (le_add_of_nonneg_left hL)
  rw [ite_eq_right h,mul_zero,add_zero]
  exact (sum_le_sum (hx i hi h)).trans (frequency_product D B hd (f i)
    (hf i hi h) (hc i hi h))

end

end Collatz.Moment
