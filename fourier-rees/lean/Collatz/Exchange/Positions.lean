module

public import Collatz.Exchange.Selection

/-!
# Reading the rank and inverse power at an exchange
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Opportunities (place mixed rank_pair mixed_match crop_letter)
open Matching Fourier

variable {n s r j : ℕ} {C : ℕ → Cut} {c : Cut}

lemma paired (hc : Spaced n r C) :
    (↑(range r) : Set ℕ).PairwiseDisjoint fun i => (C i).slots n := by
  intro i hi j hj hn
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  rcases lt_or_gt_of_ne hn with h|h
  · have := separated_slots hc (mem_range.mp hj) h h₂ h₁
    omega
  have := separated_slots hc (mem_range.mp hi) h h₁ h₂
  omega

theorem hits_eq (hc : Spaced n r C) (test : ℕ → Prop) :
    hits (selection n r C) test =
      ∑ i ∈ range r, ∑ j ∈ range (C i).pairs, if test ((C i).index n j) then 1 else 0 := by
  rw [hits,card_eq_sum_ones,sum_filter,selection,sum_biUnion (paired hc)]
  refine sum_congr rfl fun i hi => ?_
  rw [Cut.slots,sum_image (Cut.inj (hc.1 i (mem_range.mp hi)))]

lemma mixed_part (w : Bits n) (hc : c.stop ≤ n) (hj : j < c.pairs) :
    Mixed (place w) (c.index n j) ↔ mixed (c.part w) (2*j) := by
  have hh := index_eq hc hj
  rw [mixed_match w hh.2 hh.1,mixed,mixed,Cut.part,crop_letter _ _ (by omega),
    crop_letter _ _ (by omega),add_assoc]

lemma rank_part (w : Bits n) (hs : count w + 1 = s) (hc : c.stop ≤ n)
    (hj : j < c.pairs) (hm : mixed (c.part w) (2*j)) :
    rank (place w) (c.index n j) + 1 = c.remaining s w - ones (c.part w) (2*j) := by
  rw [rank_pair w hs (index_eq hc hj).1 ((mixed_part w hc hj).mpr hm),
    crop_ones w hc (by omega : 2*j ≤ 2*c.pairs),Cut.remaining,Cut.part]
  omega

lemma inverse_part (hc : c.stop ≤ n) (hj : j < c.pairs) (p : ℕ) :
    (n+1-(c.index n j+1)+p)+1 = c.start+p+2+2*j := by
  have := (index_eq hc hj).1
  omega

end

end Collatz.Exchange
