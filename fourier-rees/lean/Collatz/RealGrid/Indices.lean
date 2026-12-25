module

public import Collatz.RealGrid.Logarithm

/-!
# A typical candidate and its amplitude before the final mark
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

lemma Exit.good (h : Exit x u e k H r t)
    (hi : Nat.log 2 (r+1) = i) (hn : level i = n)
    (hu : 1 ≤ i) (hw : |(ones x (2*t):ℝ)-2*p*t| ≤ width n) :
    Good p (threshold u e k) n (t,ones x (2*t)) := by
  have ht := low hi hn h.twice hu
  exact ⟨ht,high hi hn h.time,hw,h.event.2.1,
    h.overshoot ((base_pos _).trans_le ht)⟩

lemma Exit.past (h : Exit x u e k H r t)
    (ht : base n ≤ t) (hj : r < t+mark (future n t x) (12*n)) :
    |raw u e k x r| ≤ r := by
  let y := future n t x
  have he := h.time
  have hr : r-t < mark y (12*n) := by unfold y; omega
  have hb := prior hr
  have ha := h.over_bound ((base_pos _).trans_le ht)
  have hx : 0 ≤ amp (threshold u e k) (t,ones x (2*t)) := by
    rw [h.amplitude]
    exact abs_nonneg _
  have hl := h.later ((depth_le_base _).trans ht) (hr.le.trans (mark_bound _ _))
  rw [Nat.add_sub_of_le he] at hl
  rw [hl]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb.le) hx)
  rw [h.amplitude,goal_exp]
  have hh : |raw u e k x t| ≤ 1 := ha.trans (by norm_num [Precision.δ])
  refine (mul_le_of_le_one_left (by positivity) hh).trans ((target_le n).trans ?_)
  exact_mod_cast ht.trans he

end

end Collatz.RealGrid
