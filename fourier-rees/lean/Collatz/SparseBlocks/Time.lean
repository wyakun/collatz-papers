module

public import Collatz.SparseBlocks.Scales

/-!
# How much a first run can cost
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

def index (L : ℕ) := BinaryExit.testLength (Nat.log 2 (L+1))

lemma index_bound (L : ℕ) : index L ≤ L := by
  unfold index BinaryExit.testLength
  have hl := Nat.log_le_self 2 (L+1)
  omega

lemma price_bound (L : ℕ) : RunCost.charge L ≤ 513*((index L:ℝ)+1) := by
  have h : Real.log (1+(L:ℝ)) ≤ Watch.fee L := by
    apply Real.log_le_log (by positivity)
    linarith
  have ht : Nat.log 2 (L+1) + 1 ≤ 512*(index L+1) := by
    unfold index BinaryExit.testLength
    omega
  have he : ((Nat.log 2 (L+1):ℕ):ℝ) + 1 ≤ 512*((index L:ℝ)+1) := by exact_mod_cast ht
  unfold RunCost.charge
  linarith only [h,Watch.fee_bound L,he,Nat.cast_nonneg (α:=ℝ) (index L)]

lemma index_power {K L : ℕ} (hk : 1 ≤ K) (hi : index L = K) :
    period K ^ 20 ≤ L+1 := by
  rw [period,← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul]
  apply le_trans _ (Nat.pow_log_le_self 2 (by omega : L+1 ≠ 0))
  apply Nat.pow_le_pow_right (by decide)
  unfold index BinaryExit.testLength at hi
  omega

lemma horizon {K L : ℕ} (hk : 1 ≤ K) (hi : index L = K) :
    tail K + span K ≤ L := by
  have ht : 4*span K ≤ period K^20 := by
    refine (Nat.mul_le_mul_right _ (period_min K)).trans ?_
    rw [span,← pow_succ']
    exact Nat.pow_le_pow_right (period_pos K) (by decide)
  have := span_pos K
  have := tail_le K
  have := index_power hk hi
  omega

end

end Collatz.SparseBlocks
