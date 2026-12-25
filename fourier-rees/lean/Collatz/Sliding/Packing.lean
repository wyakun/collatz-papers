module

public import Collatz.Sliding.Cover

/-!
# Disjoint sets of starting positions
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

lemma disjoint (K H u e : ℕ) (k : ℤ) (x : Bits N) :
    (↑(events K H u e k x) : Set ℕ).PairwiseDisjoint (choices K) := by
  intro t ht t' ht' hne
  have h := (events_iff.mp ht).2
  have h' := (events_iff.mp ht').2
  apply Finset.disjoint_left.mpr
  intro m hm hm'
  obtain ⟨_,_⟩ := choices_iff.mp hm
  obtain ⟨_,_⟩ := choices_iff.mp hm'
  rcases lt_or_gt_of_ne hne with he|he
  · have := h.far h' he
    omega
  have := h'.far h he
  omega

lemma packing (K H u e : ℕ) (k : ℤ) (x : Bits N) :
    ((events K H u e k x).biUnion (choices K)).card =
      span K * (events K H u e k x).card := by
  rw [card_biUnion (disjoint K H u e k x)]
  exact (sum_congr rfl (fun _t ht => (events_iff.mp ht).2.card)).trans
    (by simp [mul_comm])

lemma cover (p : ℝ) (K H u e : ℕ) (k : ℤ) (x : Bits N) (hd : 2*H ≤ D) (hn : 2*D ≤ N) :
    (events K H u e k x).biUnion (choices K) ⊆
      range (smooth p K) ∪ testing p K D (hit K u e k x) := by
  intro m hm
  obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hm
  obtain ⟨ht,h⟩ := events_iff.mp ht
  have hf := h.fits hm ht hd
  rcases lt_or_ge m (smooth p K) with hl|hl
  · exact mem_union_left _ (mem_range.mpr hl)
  exact mem_union_right _ (testing_iff.mpr ⟨hl,hf,h.hit hm (by omega)⟩)

end

end Collatz.Sliding
