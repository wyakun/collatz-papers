module

public import Collatz.Opening.BinaryExit

/-!
# The expected number of changes in a final interval
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

open Collatz.Subspace (numerator)
open BinaryExit (Break origin)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

lemma prefix_mean (p : ℝ) {j : ℕ} (h : j ≤ N) :
    E p (fun x : Bits N => (ones x j:ℝ)) = j*p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [E_append]
  simp only [ones_append_left _ _ le_rfl,E_const]
  exact mean p j

lemma score_change (ha : Active p (index L)) (u e : ℕ) (k : ℤ) (x : Bits N) :
    score (Miss p L u e k x) ≤ (ones x (2*L):ℝ) - ones x (2*(L-tail (index L))) := by
  have hm := Exchange.ones_mono x (show 2*(L-tail (index L)) ≤ 2*L by omega)
  by_cases h : Miss p L u e k x
  · have hq : ¬Quiet L x := fun hq => h.outside ⟨ha,hq,h.few⟩
    have hl : ones x (2*(L-tail (index L))) + 1 ≤ ones x (2*L) :=
      Nat.succ_le_of_lt (lt_of_le_of_ne hm hq)
    rw [score_of h,le_sub_iff_add_le,add_comm]
    exact_mod_cast hl
  rw [score_zero h]
  exact sub_nonneg.mpr (by exact_mod_cast hm)

theorem change_mean (hp : Bias p) (ha : Active p (index L))
    (hn : 2*L ≤ N) (u e : ℕ) (k : ℤ) :
    E p (fun x : Bits N => score (Miss p L u e k x)) ≤
      2*(tail (index L):ℝ)*p := by
  apply (E_mono hp (score_change ha u e k)).trans
  have hh := horizon ha.1 (rfl : index L = index L)
  rw [E_sub,prefix_mean p hn,prefix_mean p (by omega)]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  exact le_of_eq (by ring)

end

end Collatz.Opening
