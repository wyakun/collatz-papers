module

public import Collatz.Watch.Book

/-!
# A finite list of class representatives
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- Equivalence for the initial H positions, including only internal
carries. A class has an integer label smaller than the first modulus. -/
def Match (g : Grid) (H : ℕ) (k l : ℤ) :=
  g.Same (H-1) k l ∧ charge g k H = charge g l H

variable {g : Grid} {H : ℕ} {k l o : ℤ}

lemma Match.symm (he : Match g H k l) : Match g H l k :=
  ⟨fun i hi => (he.1 i hi).symm,he.2.symm⟩

lemma Match.trans (he : Match g H k l) (he' : Match g H l o) :
    Match g H k o :=
  ⟨fun i hi => (he.1 i hi).trans (he'.1 i hi),he.2.trans he'.2⟩

lemma matching_rep (g : Grid) (H : ℕ) (k : ℤ) :
    Match g H (rep g k) k := by
  have h := same_num (rep_mod g k)
  refine ⟨fun i _ => ?_,same_charge h H⟩
  rw [Grid.carry,Grid.carry,h,h]

lemma label_exists (g : Grid) (H : ℕ) (k : ℤ) :
    ∃ d : ℕ, Match g H d k := ⟨_,matching_rep g H k⟩

def number (g : Grid) (H : ℕ) (k : ℤ) := Nat.find (label_exists g H k)

lemma number_spec (g : Grid) (H : ℕ) (k : ℤ) : Match g H (number g H k) k :=
  Nat.find_spec (label_exists g H k)

lemma number_bound (g : Grid) (H : ℕ) (k : ℤ) : number g H k < (g.A 0).toNat :=
  (Nat.find_min' (label_exists g H k) (matching_rep g H k)).trans_lt (rep_bound _ _)

lemma Match.le (h : Match g H k l) : number g H k ≤ number g H l :=
  Nat.find_min' (label_exists g H k) ((number_spec g H l).trans h.symm)

lemma Match.eq (h : Match g H k l) : number g H k = number g H l :=
  le_antisymm h.le h.symm.le

lemma Match.of_eq (h : number g H k = number g H l) : Match g H k l := by
  have h' := number_spec g H k
  rw [h] at h'
  exact h'.symm.trans (number_spec g H l)

def book (g : Grid) (H : ℕ) :=
  (range (g.A 0).toNat).filter fun d : ℕ => number g H d = d

lemma in_book (g : Grid) (H : ℕ) (k : ℤ) : number g H k ∈ book g H :=
  mem_filter.mpr ⟨mem_range.mpr (number_bound _ _ _),(number_spec g H k).eq⟩

lemma book_apart (g : Grid) (H : ℕ) :
    Apart g H ((book g H).image (fun i : ℕ => (i:ℤ))) := by
  intro k hk l hl he hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  have h := Match.eq (show Match g H i j from ⟨he,hc⟩)
  rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at h
  exact congrArg Nat.cast h

end

end Collatz.Watch
