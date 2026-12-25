module

public import Collatz.Watch.Tail

/-!
# The logarithmic tail of a carry record
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

abbrev Label (r : ℕ) :=
  Fin (2*box r+1) × (Fin (Nat.log 2 (r+1)+2) → Fin 19)

def tag (g : Grid) (k : ℤ) (r : ℕ) : Label r :=
  (Fin.ofNat _ (total g k r+box r).toNat,
   fun i => digit (g.carry k (r-1+i.val)))

variable {g : Grid} {k l : ℤ} {r n : ℕ}

lemma tag_total (hk : ∀ j < r, Visible g k j) (hl : ∀ j < r, Visible g l j)
    (he : tag g k r = tag g l r) : total g k r = total g l r := by
  have he' := congrArg (fun x : Label r => x.1.val) he
  change (total g k r+box r).toNat%(2*box r+1) =
    (total g l r+box r).toNat%(2*box r+1) at he'
  have h := abs_le.mp (total_bound hk)
  have h' := abs_le.mp (total_bound hl)
  rw [Nat.mod_eq_of_lt (by omega : (total g k r+box r).toNat < 2*box r+1),
    Nat.mod_eq_of_lt (by omega : (total g l r+box r).toNat < 2*box r+1)] at he'
  omega

theorem tag_carries (hs : Short g n) (hg : ∀ j < n, g.gain j = 4)
    (hk : ∀ j < r, Visible g k j) (hl : ∀ j < r, Visible g l j)
    (he : tag g k r = tag g l r) (hn : length r ≤ n) :
    g.Same (length r) k l := by
  have hd : δ < 1/18 := by norm_num [δ]
  intro j hj
  have hj' := hj.trans_le hn
  by_cases hi : j+1 < r
  · exact real_carry hk hl (hg j hj') (tag_total hk hl he) hi
  let a : Fin (Nat.log 2 (r+1)+2) := ⟨j-(r-1),by unfold length at hj; omega⟩
  have hm := congrArg (fun x : Label r => x.2 a) he
  change digit (g.carry k (r-1+(j-(r-1)))) = digit (g.carry l (r-1+(j-(r-1)))) at hm
  rw [Nat.add_sub_of_le (by omega : r-1 ≤ j)] at hm
  exact decode ((hs.valid hd k).size j hj') ((hs.valid hd l).size j hj') hm

end

end Collatz.Watch
