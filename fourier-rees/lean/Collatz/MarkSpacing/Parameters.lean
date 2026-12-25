module

public import Collatz.MarkSpacing.Scale

/-!
# The logarithmic step distribution
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

def A := -log 4
def B := log 3

lemma B_pos : 0 < B := log_pos (by norm_num)
lemma B_small : B < log 4 := log_lt_log (by norm_num) (by norm_num)
lemma B_upper : B ≤ 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  unfold B
  linarith
lemma log4_pos : 0 < log 4 := log_pos (by norm_num)
lemma log4_upper : log 4 ≤ 3 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma A_form : A = -2 * log 2 := by
  rw [A,show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num

lemma A_small : |A| ≤ log 4 := by
  rw [A,abs_neg,abs_of_pos log4_pos]

lemma log4_le : log 4 ≤ 2*B := by
  have h := log_lt_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)<3^2)
  rw [log_pow] at h
  push_cast at h
  exact h.le

lemma step_le : A+2*B ≤ B := by unfold A; linarith [B_small]

lemma A_upper : |A+2*B| ≤ log 4 := by
  rw [abs_le]
  constructor
  · unfold A
    linarith [B_pos]
  exact step_le.trans B_small.le

lemma growth : exp (A+2*B) = 9/4 := by
  rw [A,B,exp_add,exp_neg,exp_log (by norm_num),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    exp_nat_mul,exp_log (by norm_num)]
  norm_num

end

end Collatz.MarkSpacing
