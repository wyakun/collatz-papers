module

public import Collatz.Exchange.Character

/-!
# The mixed white count in each independent segment
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Matching
open Opportunities (mixed place)

variable {n s j : ℕ} {c : Cut}

def decision (u e : ℕ) (k : ℤ) {n : ℕ} (w : Bits n) :=
  RunCost.whiteAt (grid u e w) δ k

def hit (u e : ℕ) (k : ℤ) (w : Bits n) (j : ℕ) :=
  if mixed w (2*j) then (decision u e k w j).toNat else 0

def successes (D u e : ℕ) (k : ℤ) (w : Bits n) := ∑ j ∈ range D, hit u e k w j

def whites (D u e : ℕ) (k : ℤ) (w : Bits n) :=
  ∑ j ∈ range D, (decision u e k w j).toNat

theorem mixed_white (w : Bits n) (hs : count w + 1 = s) (hc : c.stop ≤ n)
    (hj : j < c.pairs) (hm : mixed (c.part w) (2*j)) (h p : ℕ) (k : ℤ) :
    let x := c.index n j
    Rees.Away (right (n+1) h p k (rank (place w) x) x) δ ↔
      decision (c.remaining s w+h) (c.start+p+2) k (c.part w) j = true := by
  dsimp only [right,decision]
  apply white_test (by omega)
  · have he := rank_part w hs hc hj hm
    have hi : height (c.remaining s w+h) (c.part w) j =
        rank (place w) (c.index n j) + 1 + h := by
      unfold height
      omega
    change (3:ℤ)^height (c.remaining s w+h) (c.part w) j =
      ↑((3:ℕ)^(rank (place w) (c.index n j)+1+h))
    rw [hi]
    norm_cast
  change (2:ℤ)^depth (c.start+p+2) j = ↑((2:ℕ)^(n+1-(c.index n j+1)+p+1))
  rw [inverse_part hc hj p,depth]
  norm_cast

lemma hit_eq (w : Bits n) (hs : count w + 1 = s) (hc : c.stop ≤ n)
    (hj : j < c.pairs) (h p : ℕ) (k : ℤ) :
    (if success (right (n+1) h p k) δ (place w) (c.index n j) then 1 else 0) =
      hit (c.remaining s w+h) (c.start+p+2) k (c.part w) j := by
  by_cases he : mixed (c.part w) (2*j)
  · simp only [success,mixed_part w hc hj,he,true_and,mixed_white w hs hc hj he h p k,hit,
      ite_true]
    cases decision (c.remaining s w+h) (c.start+p+2) k (c.part w) j <;> simp
  simp [success,mixed_part w hc hj,he,hit]

theorem actual_hits (w : Bits n) (hs : count w + 1 = s)
    {C : ℕ → Cut} {r : ℕ} (hc : Spaced n r C) (h p : ℕ) (k : ℤ) :
    Fourier.hits (selection n r C) (success (right (n+1) h p k) δ (place w)) =
      ∑ i ∈ range r, successes (C i).pairs ((C i).remaining s w+h) ((C i).start+p+2)
        k ((C i).part w) := by
  rw [hits_eq hc]
  apply sum_congr rfl
  intro i hi
  exact sum_congr rfl fun j hj => hit_eq w hs (hc.1 i (mem_range.mp hi)) (mem_range.mp hj) _ _ _

end

end Collatz.Exchange
