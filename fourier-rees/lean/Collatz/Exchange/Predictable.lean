module

public import Collatz.Exchange.Segment
public import Collatz.Conditioning.Weighted

/-!
# Identifying predictable white and mixed counts
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Conditioning
open Opportunities (mixed mixed_iff)

variable {m n j : ℕ}

lemma decision_prefix (u e : ℕ) (k : ℤ) (a : Bits n) (b : Bits m) (hj : 2*j ≤ n) :
    decision u e k (Fin.append a b) j = decision u e k a j := by
  apply Bool.eq_iff_iff.mpr
  unfold decision RunCost.whiteAt
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [RunCost.phase,Collatz.Subspace.Grid.num,grid,
    Collatz.Subspace.Grid.ofPowers,height,ones_append_left a b hj]

lemma mixed_prefix (a : Bits n) (b : Bits m) (hj : j+1 < n) :
    mixed (Fin.append a b) j ↔ mixed a j := by
  rw [mixed_iff _ (by omega : j+1 < n+m),mixed_iff _ hj,
    ones_append_left _ _ (by omega : j+2 ≤ n),ones_append_left _ _ (by omega : j ≤ n)]

lemma mixed_last (a : Bits n) (b : Bits 2) :
    mixed (Fin.append a b) n ↔ count b = 1 := by
  rw [mixed_iff _ (by omega : n+1 < n+2)]
  change count (Fin.append a b) = _ ↔ _
  rw [count_append,ones_append_left _ _ le_rfl]
  simp [count]

lemma hit_prefix (u e : ℕ) (k : ℤ) (a : Bits n) (b : Bits m) (hj : 2*j+1 < n) :
    hit u e k (Fin.append a b) j = hit u e k a j := by
  simp only [hit,mixed_prefix a b hj,decision_prefix u e k a b (show 2*j ≤ n by omega)]

theorem predictable (u e D : ℕ) (k : ℤ) :
    @Predictable (2*D) (whites D u e k) (successes D u e k) := by
  induction D with
  | zero =>
    unfold whites successes
    simp only [range_zero,sum_empty]
    exact Predictable.start
  | succ D ih =>
    rw [Nat.mul_succ]
    refine Predictable.step ih (fun a => decision u e k a D) ?_ ?_
    · intro a b
      rw [whites,sum_range_succ,decision_prefix _ _ _ a b le_rfl]
      congr 1
      apply sum_congr rfl
      exact fun j hj => congrArg Bool.toNat
        (decision_prefix _ _ _ a b (Nat.mul_le_mul_left _ (mem_range.mp hj).le))
    intro a b
    rw [successes,sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j hj => hit_prefix u e k a b
        (by have := mem_range.mp hj; omega)
    simp only [hit,mixed_last a b,decision_prefix _ _ _ a b le_rfl]

end

end Collatz.Exchange
