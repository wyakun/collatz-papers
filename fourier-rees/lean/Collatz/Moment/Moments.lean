module

public import Collatz.Moment.Penalty

/-!
# From a cost estimate to a sum of high moments
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

variable {I K : Type*} (P : Sample I) {r C L : ℝ}

lemma expectation_sum (B : Finset K) (x : K → I → ℝ) :
    (∑ k ∈ B, P.mean (x k)) = P.mean (fun i => ∑ k ∈ B, x k i) :=
  (P.mean_sum B (fun i k => x k i)).symm

/-- The last bound is checked at each individual word. Its proof can
use a different code for each word. No independence between codes
is needed. -/
theorem sum_moment (B : Finset K) (z : K → ℝ) (f c : K → I → ℝ)
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hz : ∀ k ∈ B, 0 ≤ z k ∧ z k ≤ P.mean (f k))
    (hf : ∀ k ∈ B, ∀ i ∈ P.labels, 0 ≤ f k i ∧ f k i ≤ 1)
    (hc : ∀ k ∈ B, P.mean (fun i => f k i * Real.exp (c k i)) ≤ C)
    (hl : ∀ i ∈ P.labels, ∑ k ∈ B, Real.exp (-(r-1)*c k i) ≤ L) :
    ∑ k ∈ B, z k^r ≤ C^(r-1)*L := by
  calc
    _ ≤ ∑ k ∈ B, C^(r-1)*P.mean (fun i => Real.exp (-(r-1)*c k i)) := by
      apply sum_le_sum
      intro k hk
      exact (Real.rpow_le_rpow (hz k hk).1 (hz k hk).2 (by linarith : 0 ≤ r)).trans
        (penalty P _ _ hr (hf k hk) (hc k hk))
    _ ≤ _ := by
      rw [← mul_sum,expectation_sum _ _ (fun k i => Real.exp (-(r-1)*c k i))]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC _)
      exact (P.mean_mono (g := fun _ => L) hl).trans_eq (P.mean_const L)

end

end Collatz.Moment
