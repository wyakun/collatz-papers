module

public import Collatz.Matching.Large

/-!
# Counting the characters of bounded order
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {S s h p R : ℕ}

theorem brief_sum (A : Finset Index) (ha : A ⊆ nonzero h p)
    (hb : ∀ i ∈ A, Brief S s h p R i) (f : Index → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hf : ∀ i ∈ A, f i ≤ u) :
    ∑ i ∈ A, f i ≤ (((R+1)*R/2:ℕ):ℝ) * u := by
  have H := multiplicity (S := S) (s := s) (h := h) (p := p) (R := R) A
    (ha.trans (erase_subset _ _)) {0} f (fun _ => u) (fun _ _ => hu) (by
      intro i hi
      obtain ⟨r,h₁,h₂,z,hz⟩ := hb i hi
      exact ⟨r,0,h₁,h₂,mem_singleton_self _,⟨z,by simpa using hz⟩,hf i hi⟩)
  simpa using H

lemma brief_count (A : Finset Index) (ha : A ⊆ nonzero h p)
    (hb : ∀ i ∈ A, Brief S s h p R i) : A.card ≤ (R+1)*R/2 := by
  have he := brief_sum A ha hb (fun _ => 1) zero_le_one (fun _ _ => le_rfl)
  simpa using he

end

end Collatz.Matching
