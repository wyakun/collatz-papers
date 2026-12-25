module

public import Collatz.Exchange.Product

/-!
# The deterministic pairs belonging to disjoint segments
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Matching

/-- A pair is read right to left. The position in the word for
`Matching` is the smaller of its two indices from the left. -/
def Cut.index (c : Cut) (n j : ℕ) := n-(c.start+2*j+1)

def Cut.slots (c : Cut) (n : ℕ) := (range c.pairs).image (c.index n)

def selection (n r : ℕ) (C : ℕ → Cut) := (range r).biUnion fun i => (C i).slots n

variable {n r i j z : ℕ} {C : ℕ → Cut} {c : Cut}

lemma index_eq (hc : c.stop ≤ n) (hj : j < c.pairs) :
    c.index n j + (c.start+2*j) + 1 = n ∧ 0 < c.index n j := by
  unfold Cut.index
  unfold Cut.stop at hc
  omega

lemma Cut.inj (hc : c.stop ≤ n) :
    Set.InjOn (c.index n) (range c.pairs) := by
  intro j hj k hk he
  have h₁ := (index_eq hc (mem_range.mp hj)).1
  have h₂ := (index_eq hc (mem_range.mp hk)).1
  omega

lemma slot_bounds (hc : c.stop ≤ n) (hz : z ∈ c.slots n) :
    0 < z ∧ z + c.start < n ∧ n+1 ≤ z+c.stop := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have ht := mem_range.mp hj
  have he := index_eq hc ht
  unfold Cut.stop
  omega

lemma separated_slots (hc : Spaced n r C) (hi : i < r) (hj : j < i)
    {x y : ℕ} (hx : x ∈ (C i).slots n) (hy : y ∈ (C j).slots n) : x+1 < y := by
  have h₁ := slot_bounds (hc.1 i hi) hx
  have h₂ := slot_bounds (hc.1 j (hj.trans hi)) hy
  have h₃ := hc.2 i hi j hj
  omega

theorem disjoint (hc : Spaced n r C) : DisjointPairs (n+1) (selection n r C) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hx
    have ht := slot_bounds (hc.1 i (mem_range.mp hi)) hh
    exact ⟨ht.1,by omega⟩
  intro x hx y hy he
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr (separated_slots hc (mem_range.mp hj) h hy hx)
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    have h₁ := (index_eq (hc.1 _ (mem_range.mp hi)) (mem_range.mp hk)).1
    have h₂ := (index_eq (hc.1 _ (mem_range.mp hj)) (mem_range.mp hl)).1
    unfold Apart
    omega
  exact Or.inl (separated_slots hc (mem_range.mp hi) h hx hy)

end

end Collatz.Exchange
