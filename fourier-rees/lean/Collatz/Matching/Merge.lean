module

public import Collatz.Matching.Small

/-!
# The finite raw estimate with a uniform error for bounded orders
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) {h p R : ℕ}
    {J : Finset ℕ} {δ u : ℝ}

/-- Only the short-period coefficients need a separate bound.
The cutoff R may be fixed while the two moduli grow. -/
theorem raw_sum (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (hR : 0 < R) (hr : 1/(R+1:ℝ) ≤ δ) (h₀ : 0 ≤ u)
    (hb : ∀ i ∈ nonzero h p, Brief S s h p R i → amplitude hs ht h p i ≤ u) :
    rawError (sample hs ht) (schedule S) s h p ≤ (((R+1)*R/2:ℕ):ℝ) *
      (u + positive hs ht J h p (K h p) δ (rate (δ/(2*R)))) := by
  classical
  let A := nonzero h p
  let q := Brief S s h p R
  let f := amplitude hs ht h p
  change ∑ i ∈ A, f i ≤ _
  rw [← sum_filter_add_sum_filter_not A q f,mul_add]
  apply add_le_add
  · apply brief_sum (S := S) (s := s) (h := h) (p := p) _
      (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2) _ h₀
    exact fun i hi => hb i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  exact large_sum hs ht hm hd hu hR hr _ (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)

end

end Collatz.Matching
