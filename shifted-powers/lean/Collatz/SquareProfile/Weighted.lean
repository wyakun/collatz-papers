module

public import Collatz.SquareProfile.Joint

/-!
# The exact weight of one cell and the phase at the endpoint
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Real

noncomputable section

variable {t k h : ℕ}

lemma part_height (P : Bits t → Prop) (h : ℕ) (hk : k < cutoff 2 t) :
    joint P k h = part 2 k t (fun w => P w ∧ count w = bar t + h) := by
  rw [joint,layer_exact (hk.trans_le (cutoff_le (by decide : 0 < 2) t)),
    shell_sum (by decide : 0 < 2) _ (test P h),part,← normalized_shell (by decide) hk]
  simp only [contribution,test,shellCount,card_filter]
  exact hk.trans_le (cutoff_le (by decide) _)

theorem joint_cell (P : Bits t → Prop) (h : ℕ) (ht : 24 ≤ t) (hk : k < stop 2 t) :
    joint P k h = scale slope t * cost 2 slope * rho 2 slope ^ k * Z slope ^ h *
      mass slope 2 k t h P := by
  have hf := (fitted (by decide : 0 < 2) (large_square ht) hk).1
  have hb : bar t ≤ t := by have := large_square ht; omega
  rw [part_height P h (hk.trans_le (stop_le (by decide) hb)),part_sum,mass,prob_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [count_pattern hf]
  by_cases hc : 2*k+count w = bar t+h
  · simp only [hc,and_true,Slice,true_and,tilted_word tilt_slope hf w hc,mul_ite,mul_zero]
  · simp [hc,Slice]

def time (t : ℕ) := exp (t * rate 2)

def phase (t : ℕ) := finish t 0

lemma phase_lt (t : ℕ) : phase t ≤ 1 := by simpa only [phase,Nat.cast_zero,zero_add] using finish_le t 0

theorem phase_exact (t : ℕ) :
    time t * scale slope t = (Z slope) ^ phase t := by
  have hz := tilt_slope.odds.1
  have hb := tilt_slope.bpos
  rw [Real.rpow_def_of_pos hz,time,← J_square,J,scale,phase,finish,add_zero]
  rw [show B slope ^ t = exp ((t:ℝ)*log (B slope)) by rw [exp_nat_mul,exp_log hb],
      show Z slope ^ bar t = exp ((bar t:ℝ)*log (Z slope)) by rw [exp_nat_mul,exp_log hz],
      ← exp_add,← exp_add]
  congr 1
  ring

lemma phase_bounds (t : ℕ) :
    Z slope ≤ (Z slope)^phase t ∧ (Z slope)^phase t ≤ 1 := by
  have hz := tilt_slope.odds
  refine ⟨?_,Real.rpow_le_one hz.1.le hz.2.le (finish_pos t 0).le⟩
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (phase_lt t)

def factor (t k h : ℕ) :=
  cost 2 slope * rho 2 slope ^ k * Z slope ^ h * (Z slope) ^ phase t

lemma factor_nonneg (t k h : ℕ) : 0 ≤ factor t k h := by
  have hc := cost_pos tilt_slope 2
  have hr := geometric_square.1
  have hz := tilt_slope.odds.1
  unfold factor
  positivity

lemma factor_le (t k h : ℕ) :
    factor t k h ≤ cost 2 slope * rho 2 slope ^ k * Z slope ^ h := by
  have hc := cost_pos tilt_slope 2
  have hr := geometric_square.1
  have hz := tilt_slope.odds.1
  exact mul_le_of_le_one_right (by positivity) (phase_bounds t).2

theorem tilted_joint (P : Bits t → Prop) (h : ℕ) (ht : 24 ≤ t) (hk : k < stop 2 t) :
    time t * joint P k h = factor t k h * mass slope 2 k t h P := by
  rw [joint_cell P h ht hk, factor, ← phase_exact]
  ring

end

end Collatz.SquareProfile
