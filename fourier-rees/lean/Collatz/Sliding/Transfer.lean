module

public import Collatz.Sliding.Count

/-!
# From a rare white observation to every eligible test
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {u e t t' K H m D N : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

lemma Rare.fits (h : Rare K u e k x t) (hm : m ∈ choices K t)
    (ht : t < H) (hd : 2*H ≤ D) :
    m+length K ≤ D := by
  obtain ⟨_,_⟩ := choices_iff.mp hm
  have := h.start
  have := length_le K
  rw [length]
  omega

theorem Rare.hit (h : Rare K u e k x t) (hm : m ∈ choices K t)
    (hn : 2*(m+length K) ≤ N) : Sliding.hit K u e k x m := by
  obtain ⟨hm₁,hm₂⟩ := choices_iff.mp hm
  have hlen : length K = tail K + span K + K := rfl
  have hi : m + (t-m) = t := by omega
  have hi' : m + (t-m-tail K) = t-tail K := by omega
  refine ⟨t-m,⟨⟨by omega,by omega,?_,?_⟩,?_,?_⟩⟩
  · intro j hj
    exact (part_white u e k x hn (by omega : j ≤ length K)).not.mp
      (h.black (m+j) (by omega) (by omega))
  · have ha := part_ones x hn (show t-m-tail K ≤ length K by omega)
    have hb := part_ones x hn (show t-m ≤ length K by omega)
    rw [hi',h.zero] at ha
    rw [hi] at hb
    omega
  · apply (part_white u e k x hn (by omega : t-m ≤ length K)).mp
    rw [hi]
    exact h.white
  change 4*seen (segment (partGrid K u e x m) (t-m)) k (K+1) < K
  rw [← part_seen u e k x hn (by omega),hi]
  exact h.few

end

end Collatz.Sliding
