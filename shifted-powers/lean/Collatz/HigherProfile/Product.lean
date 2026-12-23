module

public import Collatz.HigherProfile.Right

/-!
# Product structure of the joint approximation
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

def model (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  coeff d * tensor (massGrid (qd d) d t) (right d c t) z

variable {d t : ℕ}

lemma grid_active (hd : 3 ≤ d) :
    ∀ᶠ t in atTop, Summable (massGrid (qd d) d t) :=
  grid_sum (tilt_qd hd).bias (qd_lt_slope hd) (by omega)

lemma grid_limit (hd : 3 ≤ d) :
    Tendsto (fun t => total (massGrid (qd d) d t)) atTop (𝓝 1) :=
  grid_total (tilt_qd hd).bias (qd_lt_slope hd) (by omega)

theorem model_cell (d : ℕ) (c : Condition) (t k h : ℕ) :
    model d c t (k,h) =
      multiplier d t h * (expected (qd d) d t k * Reversal.restriction (qd d) c t h) := by
  simp only [model,coeff,tensor,right,multiplier,expected]
  ring

lemma model_sum (hd : 3 ≤ d) (c : Condition)
    (ht : Summable (massGrid (qd d) d t)) : Summable (model d c t) :=
  (tensor_sum ht (sum_right hd _ _)).mul_left _

theorem model_total (hd : 3 ≤ d) (c : Condition)
    (ht : Summable (massGrid (qd d) d t)) :
    total (model d c t) =
      coeff d * total (massGrid (qd d) d t) * total (right d c t) := by
  rw [total,(model_sum hd c ht).tsum_prod]
  simp only [model,tensor,tsum_mul_left,tsum_mul_right,total,mul_assoc]

def column (d : ℕ) (c : Condition) (t h : ℕ) :=
  ∑' k, |working d c t (k,h)-model d c t (k,h)|

lemma column_nn (d : ℕ) (c : Condition) (t h : ℕ) :
    0 ≤ column d c t h := tsum_nonneg fun _ => abs_nonneg _

theorem column_eq (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t) (h : ℕ) :
    column d c t h = multiplier d t h *
      (∑' k, |Reversal.slice (qd d) c d t h k -
        expected (qd d) d t k * Reversal.restriction (qd d) c t h|) := by
  simp only [column,working_cell hd c ht,model_cell,← mul_sub,abs_mul,
    abs_of_nonneg (multiplier_bounds hd t h).1,tsum_mul_left]

end

end Collatz.HigherProfile
