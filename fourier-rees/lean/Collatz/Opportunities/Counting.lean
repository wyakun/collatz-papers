module

public import Collatz.Opportunities.Correspondence

/-!
# The number of omitted starts is bounded independently of the length
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Matching Rees Precision Fourier Classical

variable {W : Word} {m s j k : ℕ} {J : Finset ℕ}

theorem strict_rank (hj : Mixed W j) (hk : j+1 < k) : rank W j < rank W k := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨hw,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hw,by omega⟩
  intro h
  rcases hj with h₁|h₂
  · have := (mem_filter.mp (h (mem_filter.mpr ⟨h₁.1,by omega⟩))).2
    omega
  have := (mem_filter.mp (h (mem_filter.mpr ⟨h₂.2,hk⟩))).2
  omega

lemma count_small (hJ : DisjointPairs (m+1) J) (W : Word) :
    (((J.filter (whiteAt m W)).filter fun j => rank W j + 1 < 29).card:ℝ) ≤ 29 := by
  norm_cast
  conv_rhs => rw [← card_range 29]
  apply card_le_card_of_injOn (rank W)
  · intro j hj
    exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
  intro j hj k hk he
  obtain ⟨hj',hw⟩ := mem_filter.mp (mem_filter.mp hj).1
  obtain ⟨hk',hw'⟩ := mem_filter.mp (mem_filter.mp hk).1
  by_contra hn
  rcases hJ.2 j hj' k hk' hn with h|h
  · exact (strict_rank hw.1 h).ne he
  exact (strict_rank hw'.1 h).ne he.symm

lemma count_end (A : Finset ℕ) : ((A.filter (· < 30)).card:ℝ) ≤ 30 := by
  norm_cast
  conv_rhs => rw [← card_range 30]
  exact card_le_card fun _ h => mem_range.mpr (mem_filter.mp h).2

lemma count_core (hJ : DisjointPairs (m+1) J) (w : Bits m) (hs : count w+1 = s)
    (A : Finset ℕ) (hin : A ⊆ J.filter (whiteAt m (place w)))
    (hu : ∀ j ∈ A, 30 ≤ j ∧ 29 ≤ rank (place w) j + 1) :
    (A.card:ℝ) ≤ whiteCount s w := by
  let f (j : ℕ) := m-(j+1)
  have hf (j : ℕ) (hj : j ∈ A) : j + f j + 1 = m := by
    have := (hJ.1 _ (mem_filter.mp (hin hj)).1).2
    dsimp [f]
    omega
  have hi : Set.InjOn f A := by
    intro j hj k hk he
    have := hf j hj
    have := hf k hk
    omega
  rw [show (A.card:ℝ) = ∑ _j ∈ A, (1:ℝ) by simp,whiteCount]
  apply sum_le_sum_of_injOn f hi
  · apply image_subset_iff.mpr
    exact fun j hj => mem_range.mpr (by have := (hu j hj).1; have := hf j hj; omega)
  · exact fun j hj => (match_white w hs (by have := (hu j hj).1; omega) (hf j hj)
      (mem_filter.mp (hin hj)).2 (hu j hj).2).ge
  · exact fun _ _ _ => flag_nn _

/-- Delete the incomplete windows and the last few remaining ranks.
Disjointness makes the low ranks injective even for a very long word. -/
theorem white_comparison (hJ : DisjointPairs (m+1) J) (w : Bits m) (hs : count w+1 = s) :
    (hits J (whiteAt m (place w)):ℝ) ≤ whiteCount s w + 60 := by
  let A := J.filter (whiteAt m (place w))
  let B := A.filter fun j => rank (place w) j + 1 < 29
  let C := A.filter (· < 30)
  let T := A \ (B ∪ C)
  have ht (j : ℕ) (hj : j ∈ T) : 30 ≤ j ∧ 29 ≤ rank (place w) j + 1 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    have hb := (not_or.mp (mt mem_union.mpr h2)).1
    have hc := (not_or.mp (mt mem_union.mpr h2)).2
    exact ⟨le_of_not_gt fun h => hc (mem_filter.mpr ⟨h1,h⟩),
      le_of_not_gt fun h => hb (mem_filter.mpr ⟨h1,h⟩)⟩
  have h₁ : A.card ≤ T.card + (B.card + C.card) := by
    have h2 := card_le_card (show A ⊆ T ∪ (B ∪ C) from fun j hj => by
      by_cases hh : j ∈ B ∪ C
      · exact mem_union_right _ hh
      exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hh⟩))
    exact (h2.trans (card_union_le _ _)).trans (Nat.add_le_add_left (card_union_le B C) _)
  have h₂ : (A.card:ℝ) ≤ T.card + ((B.card:ℝ)+C.card) := by exact_mod_cast h₁
  have h₃ : (B.card:ℝ) ≤ 29 := count_small hJ _
  have h₄ : (C.card:ℝ) ≤ 30 := count_end A
  change (A.card:ℝ) ≤ _
  linarith only [h₂,h₃,h₄,count_core hJ w hs T sdiff_subset ht]

end

end Collatz.Opportunities
