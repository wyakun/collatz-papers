module

public import Collatz.RealGrid.First

/-!
# Locating the first crossing within the dyadic shell
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

def level (i : ℕ) := (i-1)/32

variable {r t i n : ℕ}

lemma low (hi : Nat.log 2 (r+1) = i) (hn : level i = n)
    (ht : r ≤ 2*t) (hu : 1 ≤ i) : base n ≤ t := by
  rw [base_power]
  have he : 2^(32*n) * 2 ≤ r+1 := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 32*n+1 ≤ Nat.log 2 (r+1) by unfold level at hn; omega)).trans
      (Nat.pow_log_le_self _ (by omega))
  omega

lemma high (hi : Nat.log 2 (r+1) = i) (hn : level i = n) (ht : t ≤ r) :
    t ≤ cap*base n := by
  rw [base_power,cap,← pow_add]
  have h : Nat.log 2 (r+1)+1 ≤ 34+32*n := by unfold level at hn; omega
  exact le_trans (by omega : t ≤ r+1)
    ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+1)).le.trans
      (Nat.pow_le_pow_right (by decide) h))

lemma enough (hi : 33 ≤ i) (hn : level i = n) : 2 ≤ base n := by
  rw [base_power]
  exact (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ 32*n by unfold level at hn; omega))

end

end Collatz.RealGrid
