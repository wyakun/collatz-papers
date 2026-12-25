module

public import Collatz.Matching.Multiplicity

/-!
# Large orders cost at most a triangular multiple of the positive sum
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) {h p R : ℕ}
    {J : Finset ℕ} {δ : ℝ}

def amplitude {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) (h p : ℕ) (i : Index) :=
  ‖(sample hs ht).coefficient (raw s S h p i.1 i.2)‖

theorem large_sum (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (hR : 0 < R) (hr : 1/(R+1:ℝ) ≤ δ) (A : Finset Index)
    (ha : A ⊆ nonzero h p) (hl : ∀ i ∈ A, ¬ Brief S s h p R i) :
    ∑ i ∈ A, amplitude hs ht h p i ≤ (((R+1)*R/2:ℕ):ℝ) *
      positive hs ht J h p (K h p) δ (rate (δ/(2*R))) := by
  unfold positive
  apply multiplicity (S := S) (s := s) (h := h) (p := p) A
    (ha.trans (erase_subset _ _)) _ _ _ (fun d _ => charge_nonneg _ _ _ _ _ _)
  intro i hi
  obtain ⟨r,h₁,h₂,d,he,h₃⟩ := choose_multiple (S := S) (s := s) (h := h) (p := p) hR i
  have ht' := h₃.trans hr
  have hd' := not_zero h₁ h₂ (hl i hi) he
  refine ⟨r,d,h₁,h₂,in_band hu hd' ht',he,?_⟩
  apply raw_large hs ht hm hd hu (by exact_mod_cast h₁ : 0 < (r:ℤ))
    (by exact_mod_cast h₂) _ ht'
  rw [Int.cast_natCast]
  exact he

end

end Collatz.Matching
