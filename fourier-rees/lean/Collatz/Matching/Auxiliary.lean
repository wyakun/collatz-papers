module

public import Collatz.Matching.Bounded

/-!
# A matching selected by an independent auxiliary word
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

/-- The mask is read from the right. A 10 in that order selects a pair. -/
def selected (L : Finset ℕ) (mask : ℕ → Bool) :=
  L.filter fun j => mask (j+1) = true ∧ mask j = false

variable {S : ℕ} {L : Finset ℕ}

lemma selected_pairs (hL : ∀ j ∈ L, Free S j) (mask : ℕ → Bool) :
    DisjointPairs S (selected L mask) := by
  refine ⟨fun j hj => hL j (mem_filter.mp hj).1,?_⟩
  intro j hj k hk hn
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  obtain ⟨hk₁,hk₂⟩ := (mem_filter.mp hk).2
  have h : j+1 ≠ k := fun e => by rw [e,hk₂] at hj₁; contradiction
  have h' : k+1 ≠ j := fun e => by rw [e,hj₂] at hk₁; contradiction
  unfold Apart
  omega

theorem brief_auxiliary {s h p R : ℕ} (hs : 0 < s) (ht : s ≤ S)
    {i : Index} (hi : i ∈ nonzero h p) (hb : Brief S s h p R i) (hr : 1 < R)
    (hL : ∀ j ∈ L, Free S j) {I : Type*} (A : Sample I) (m : I → ℕ → Bool) :
    amplitude hs ht h p i ≤ A.mean (fun t => (sample hs ht).mean
      (fun W => Real.exp (-rate (1/(R+1:ℝ)) *
        hits (selected L (m t)) (marked S i.1 i.2 W)))) := by
  conv_lhs => rw [← A.mean_const (amplitude hs ht h p i)]
  apply A.mean_mono
  exact fun t _ => brief_match hs ht hi hb hr (selected_pairs hL (m t))

end

end Collatz.Matching
