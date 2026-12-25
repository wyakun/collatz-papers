module

public import Collatz.Matching.Pairing

/-!
# From the positive exchange sum to an odd class of the true iterate
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {s S F p : ℕ} (hs : 0 < s) (ht : s ≤ S) {J : Finset ℕ} {δ R : ℝ}

def positive {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) (J : Finset ℕ)
    (h p F : ℕ) (δ γ : ℝ) :=
  ∑ k ∈ band F, charge hs ht J (right S h p k) δ γ

theorem band_error (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (h p F : ℕ) :
    (sample hs ht).error (signal (schedule S) s h p) F ≤ positive hs ht J h p F δ (rate δ) :=
  sum_le_sum (fun k _ => right_bound hs ht hm hd hu h p k)

/-- A finite form of the implication for the actual endpoint. The bound
on the positive sum is a testable condition on the same finite space. -/
theorem odd_test (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (hp : 0 < p) {b : ℕ} (hb : b%2 = 1)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ))
    (he : positive hs ht J 0 p F δ (rate δ) ≤ 1) :
    |(sample hs ht).prob (fun W => U^[s] ((schedule S W).initial s) ≡ b [MOD N p]) -
      2/(N p:ℝ)| ≤ 2*(1/(N p:ℝ) * positive hs ht J 0 p F δ (rate δ) + 7/R) := by
  have h₁ := band_error hs ht hm hd hu 0 p F
  refine (odd_bound (sample hs ht) (schedule S) hs hp hb
    (fun _ hw => first hw) (fun _ hw => terminal hw) hR hF (h₁.trans he)).trans ?_
  gcongr

end

end Collatz.Matching
