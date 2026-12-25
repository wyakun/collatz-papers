module

public import Collatz.RealWindow.Times

/-!
# Strict ordering through the first height crossing
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {n : ℕ}

lemma mark_height (y : Future n) (i : ℕ) :
    walk y (mark y i) ≤ goal i + (A+2*B) := by
  cases he : mark y i with
  | zero =>
    have h : 0 ≤ goal i := mul_nonneg (by positivity) log4_pos.le
    rw [show walk y 0 = 0 by simp [walk,position],A]
    linarith [log4_le]
  | succ j =>
    have hb := mark_bound y i
    have hp := prior (y:=y) (i:=i) (j:=j) (by omega)
    have hs := step_bound (j:=j) y (by omega)
    exact hs.trans (add_le_add_left hp.le _)

lemma mark_lt {y : Future n} (hy : Fast y) {i j : ℕ} (hi : i < j) (hj : j ≤ 12*n) :
    mark y i < mark y j := by
  have hh := reached hy hj
  have hm := mark_le (y:=y) (i:=i) (j:=mark y j) (Or.inr ((goal_mono hi.le).trans hh))
  refine lt_of_le_of_ne hm ?_
  intro he
  have hx : goal i + log 4 ≤ goal j := by
    rw [← show goal (i+1) = goal i + log 4 by simp [goal,add_mul]]
    exact goal_mono hi
  rw [← he] at hh
  exact (not_lt_of_ge (hx.trans hh)) ((mark_height y i).trans_lt
    (add_lt_add_right (step_le.trans_lt B_small) _))

lemma mark_mono {y : Future n} (hy : Fast y) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 12*n) :
    mark y i ≤ mark y j := by
  exact mark_le (Or.inr ((goal_mono hi).trans (reached hy hj)))

end

end Collatz.RealWindow
