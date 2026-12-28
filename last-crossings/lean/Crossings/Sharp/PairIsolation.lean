module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-! Isolating a term of a polynomial with at most three monomials.
Pick a coordinate where the exponents differ. If two terms minimize
that coordinate, separate them by a second one. Unless one coordinate
already has a unique minimum, the two sets of minimizers intersect
in exactly one term. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp.Pair
open Finset
open scoped Classical

/-- There are at most two coordinates whose simultaneous minimum selects
a single exponent vector. The empty choice covers a constant support. -/
theorem isolate {J : Type*} {s : Finset (J → ℕ)} (hs : s.Nonempty) (hc : s.card ≤ 3) :
    ∃ t : Finset J, t.card ≤ 2 ∧ ∃ a ∈ s,
      (∀ b ∈ s, ∀ i ∈ t, a i ≤ b i) ∧
      ∀ b ∈ s, b ≠ a → ∃ i ∈ t, a i < b i := by
  by_cases h1 : s.card ≤ 1
  · obtain ⟨a,ha⟩ := hs
    exact ⟨∅,by simp,a,ha,by simp,fun b hb ne => (ne (card_le_one.mp h1 b hb a ha)).elim⟩
  let low (i : J) := s.filter fun a => ∀ b ∈ s, a i ≤ b i
  have sub (i) : low i ⊆ s := filter_subset _ _
  have smaller (q : Finset (J → ℕ)) (clean : q ⊆ s) (hq : 1 < q.card) :
      ∃ i, (q ∩ low i).card < q.card := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    refine ⟨i,card_lt_card ⟨inter_subset_left,fun incl => hi (le_antisymm ?_ ?_)⟩⟩
    · exact (mem_filter.mp (mem_inter.mp (incl ha)).2).2 b (clean hb)
    · exact (mem_filter.mp (mem_inter.mp (incl hb)).2).2 a (clean ha)
  by_cases single : ∃ i, (low i).card ≤ 1
  · obtain ⟨i,hi⟩ := single
    obtain ⟨a,ha,hmin⟩ := s.exists_min_image (fun a => a i) hs
    refine ⟨{i},by simp,a,ha,fun b hb j hj => ?_,fun b hb ne => ⟨i,mem_singleton_self _,?_⟩⟩
    · rw [mem_singleton.mp hj]
      exact hmin b hb
    · refine lt_of_le_of_ne (hmin b hb) fun e => ne ?_
      exact card_le_one.mp hi b (mem_filter.mpr ⟨hb,fun c h => e.ge.trans (hmin c h)⟩)
        a (mem_filter.mpr ⟨ha,hmin⟩)
  push Not at single
  obtain ⟨i,hi⟩ := smaller s (Subset.refl _) (lt_of_not_ge h1)
  rw [inter_eq_right.mpr (sub i)] at hi
  obtain ⟨j,hj⟩ := smaller (low i) (sub i) (single i)
  have pos : 0 < (low i ∩ low j).card := by
    have hu := card_union_add_card_inter (low i) (low j)
    have hsub := card_le_card (union_subset (sub i) (sub j))
    have hli := single i
    have hlj := single j
    omega
  have one : (low i ∩ low j).card ≤ 1 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨ai,aj⟩ := mem_inter.mp ha
  have u := (mem_filter.mp ai).2
  have v := (mem_filter.mp aj).2
  refine ⟨{i,j},card_le_two, a, sub i ai, ?_, ?_⟩
  · intro b hb l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact u b hb
    · rw [mem_singleton.mp hl]
      exact v b hb
  · intro b hb ne
    by_cases h : a i < b i
    · exact ⟨i,mem_insert_self _ _,h⟩
    refine ⟨j,mem_insert_of_mem (mem_singleton_self _),lt_of_not_ge fun g => ne ?_⟩
    exact card_le_one.mp one b (mem_inter.mpr
      ⟨mem_filter.mpr ⟨hb,fun c hc => (le_of_not_gt h).trans (u c hc)⟩,
       mem_filter.mpr ⟨hb,fun c hc => g.trans (v c hc)⟩⟩) a ha

end Crossings.Sharp.Pair
