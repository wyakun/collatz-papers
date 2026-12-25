module

public import Collatz.RealWindow.Fast

/-!
# Multipliers at the marked crossing times
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n : ℕ}

def multiplier (y : Future n) (i : ℕ) := exp (walk y (mark y i))

lemma lower {y : Future n} (hy : Fast y) {i : ℕ} (hi : i ≤ 12*n) :
    (4:ℝ)^i ≤ multiplier y i := by
  rw [← goal_exp]
  exact exp_le_exp.mpr (reached hy hi)

lemma upper (y : Future n) (i : ℕ) : multiplier y i ≤ (4:ℝ)^i*(9/4) := by
  rw [← goal_exp,← growth,← exp_add]
  exact exp_le_exp.mpr (mark_height y i)

theorem schedule {y : Future n} (hy : Fast y) : Schedule (multiplier y) (12*n) where
  zero := by simp [multiplier,mark_zero,walk,position]
  pos i _ := exp_pos _
  next i hi := by
    have hh := upper y (i+1)
    rw [pow_succ] at hh
    linarith only [hh,lower hy hi.le]
  last := lower hy le_rfl

end

end Collatz.RealWindow
