module

public import Collatz.Sliding.Moment

/-!
# Agreement with the grid on a cropped interval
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

variable {K N m : ℕ}

def partGrid (K u e : ℕ) (x : Bits N) (m : ℕ) :=
  grid (u-ones x (2*m)) (e+2*m) (takeAt K m x)

lemma part_ones (x : Bits N) (hn : 2*(m+length K) ≤ N) {i : ℕ}
    (hi : i ≤ length K) :
    ones x (2*(m+i)) = ones x (2*m) + ones (takeAt K m x) (2*i) := by
  rw [mul_add]
  exact Opportunities.crop_ones x (by omega) (by omega)

lemma part_agree (u e : ℕ) (k : ℤ) (x : Bits N) (hn : 2*(m+length K) ≤ N) :
    Watch.Agree (segment (grid u e x) m) (partGrid K u e x m) k k (length K) := by
  have ha (i : ℕ) (hi : i ≤ length K) :
      (segment (grid u e x) m).A i = (partGrid K u e x m).A i := by
    change (3:ℤ)^Exchange.height u x (m+i) =
      3^Exchange.height (u-ones x (2*m)) (takeAt K m x) i
    rw [Exchange.height,Exchange.height,part_ones x hn hi,Nat.sub_sub]
  have hc (i : ℕ) : (segment (grid u e x) m).C i = (partGrid K u e x m).C i := by
    change (2:ℤ)^Exchange.depth e (m+i) = 2^Exchange.depth (e+2*m) i
    rw [Exchange.depth,Exchange.depth,mul_add,Nat.add_assoc]
  exact ⟨ha,fun i hi => by simp only [Grid.num,ha i hi,hc i]⟩

lemma part_white (u e : ℕ) (k : ℤ) (x : Bits N) (hn : 2*(m+length K) ≤ N)
    {i : ℕ} (hi : i ≤ length K) :
    White (grid u e x) k (m+i) ↔ White (partGrid K u e x m) k i := by
  change White (segment (grid u e x) m) k i ↔ _
  unfold White
  rw [(part_agree u e k x hn).white hi]

lemma part_seen (u e : ℕ) (k : ℤ) (x : Bits N) (hn : 2*(m+length K) ≤ N)
    {i j : ℕ} (hi : i+j ≤ length K) :
    seen (segment (grid u e x) (m+i)) k j = seen (segment (partGrid K u e x m) i) k j := by
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.mp ha
  change (whiteAt (grid u e x) δ k (m+i+a)).toNat = (whiteAt (partGrid K u e x m) δ k (i+a)).toNat
  rw [Nat.add_assoc]
  exact congrArg Bool.toNat ((part_agree u e k x hn).white (by omega : i+a ≤ length K))

end

end Collatz.Sliding
