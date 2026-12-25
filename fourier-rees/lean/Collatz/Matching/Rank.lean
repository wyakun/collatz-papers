module

public import Collatz.Matching.Turn

/-!
# Ranks before a pair are unchanged by disjoint exchanges
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

/-- Number of ones strictly before the pair, including the initial one. -/
def rank (W : Word) (j : ℕ) := (W.filter (· < j)).card

variable {W : Word} {s S i j k : ℕ}

lemma rank_at (hw : W ∈ words s S) (hi : i < s) :
    rank W ((schedule S W).E i) = i := by
  let G := schedule S W
  have he : W.filter (· < G.E i) = (range i).image G.E := by
    ext j
    rw [mem_filter,mem_image,occurs hw]
    constructor
    · rintro ⟨⟨k,_,rfl⟩,hl⟩
      exact ⟨k,mem_range.mpr (G.inc.lt_iff_lt.mp hl),rfl⟩
    rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,(mem_range.mp hk).trans hi,rfl⟩,G.inc (mem_range.mp hk)⟩
  rw [rank,he,card_image_of_injective _ G.inc.injective,card_range]

lemma rank_mem (hw : W ∈ words s S) (hj : j ∈ W) :
    rank W j < s ∧ (schedule S W).E (rank W j) = j := by
  obtain ⟨i,hi,rfl⟩ := (occurs hw).mp hj
  rw [rank_at hw hi]
  exact ⟨hi,rfl⟩

lemma rank_turn (h : k ≠ j+1) : rank (turn j W) k = rank W k := by
  have he : (turn j W).filter (· < k) =
      (W.filter (· < k)).image (Equiv.swap j (j+1)) := by
    ext i
    change i ∈ (turn j W).filter (· < k) ↔ i ∈ turn j (W.filter (· < k))
    rw [mem_filter,turn_iff,turn_iff,mem_filter]
    refine and_congr_right fun _ => ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [rank,he,card_image_of_injective _ (Equiv.swap j (j+1)).injective,rank]

lemma rank_same : rank (turn j W) j = rank W j := by
  have he : (turn j W).filter (· < j) = W.filter (· < j) := by
    ext i
    rw [mem_filter,mem_filter]
    by_cases hi : i < j
    · rw [turn_other (by omega) (by omega)]
    simp [hi]
  rw [rank,he,rank]

end

end Collatz.Matching
