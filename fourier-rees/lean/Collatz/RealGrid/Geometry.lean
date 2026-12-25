module

public import Collatz.RealGrid.RealEvent

/-!
# Counting the marked white points on the grid
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N H r t n : ℕ} {k : ℤ} {x : Bits N}

theorem marked_subset {y : Future n} (hy : Fast y)
    (ht : ∀ i ≤ 12*n, t+mark y i ≤ r) (f : ℕ → ℕ) :
    ∑ i ∈ range (12*n+1), f (t+mark y i) ≤ ∑ j ∈ range (Watch.length r), f j := by
  apply sum_le_sum_of_injOn (fun i => t+mark y i)
  · intro i hi j hj he
    change t+mark y i = t+mark y j at he
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases lt_trichotomy i j with hl|hl|hl
    · have := mark_lt hy hl hj'
      omega
    · exact hl
    have := mark_lt hy hl hi'
    omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((ht i (Nat.le_of_lt_succ (mem_range.mp hi))).trans_lt (beyond _))
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => Nat.zero_le _

theorem Exit.count (h : Exit x u e k H r t)
    (ht : base n ≤ t) (hy : Fast (future n t x)) :
    RealMarks.whites (multiplier (future n t x)) (12*n)
      (amp (threshold u e k) (t,ones x (2*t))) ≤ seen (grid u e x) k (Watch.length r) := by
  apply le_trans _ (marked_subset hy (fun i hi => h.covers ht hy hi)
    (fun j => (whiteAt (grid u e x) δ k j).toNat))
  exact le_of_eq (sum_congr rfl (fun i hi => h.color ht hy (Nat.le_of_lt_succ (mem_range.mp hi))))

end

end Collatz.RealGrid
