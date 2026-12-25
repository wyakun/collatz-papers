module

public import Collatz.RealGrid.Geometry

/-!
# Each typical real exit with few whites is counted
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N H r t i n : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

theorem Exit.recorded (h : Exit x u e k H r t)
    (hi : Nat.log 2 (r+1) = i) (hn : level i = n) (hu : 1 ≤ i)
    (hw : |(ones x (2*t):ℝ)-2*p*t| ≤ width n)
    (hc : 20*seen (grid u e x) k (Watch.length r) ≤ n) :
    1 ≤ total n (threshold u e k) (candidates p (threshold u e k) n H) x := by
  have ha := h.good hi hn hu hw
  have h0 := h.room
  have h1 := h.budget
  refine total_ge x ha h.budget (ones_le _ (by omega)) h.event (test_ok ?_)
  intro hy
  exact (Nat.mul_le_mul_left _ (h.count ha.lo hy)).trans hc

end

end Collatz.RealGrid
