module

public import Collatz.Watch.Windows

/-!
# The white count in an observation and the remaining word
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

def seen (g : Grid) (k : ℤ) (n : ℕ) :=
  ∑ i ∈ range n, (whiteAt g δ k i).toNat

lemma seen_pos {g : Grid} {k : ℤ} {H : ℕ} (h : cut g k H < 2*H) :
    1 ≤ seen g k (length (cut g k H)) := by
  obtain ⟨i,_,hi,hw,_⟩ := complete h
  have hi' := mem_range.mpr (hi.trans_lt (beyond _))
  have hh := single_le_sum
    (f := fun j => (whiteAt g δ k j).toNat) (fun _ _ => Nat.zero_le _) hi'
  rwa [show whiteAt g δ k i = true from hw] at hh

lemma seen_add (g : Grid) (k : ℤ) (m n : ℕ) :
    seen g k (m+n) = seen g k m + seen (segment g m) k n := by
  unfold seen
  rw [sum_range_add]
  rfl

lemma Agree.seen_eq {g g' : Grid} {k l : ℤ} {r : ℕ}
    (h : Agree g g' k l r) : seen g k r = seen g' l r :=
  sum_congr rfl fun _i hi => congrArg Bool.toNat (h.white (mem_range.mp hi).le)

/-- Price including the observations of all complete pieces. -/
def whole (β a : ℝ) (D H : ℕ) (k : ℤ) (g : Grid) :=
  exp (-β*seen g k D + 2*a*charge g k H)

/-- Price of the first complete piece, zero on the unfinished event. -/
def initial (β a : ℝ) (H : ℕ) (k : ℤ) (g : Grid) :=
  if cut g k H < 2*H then exp (-β*seen g k (length (cut g k H)) + 2*a*fee (cut g k H))
  else 0

def atRadius (r : ℕ) {n : ℕ} (f : Bits n → ℝ) (u e H : ℕ) (k : ℤ) (x : Bits n) :=
  if cut (grid u e x) k H = r then f x else 0

end

end Collatz.Watch
