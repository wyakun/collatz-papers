module

public import Collatz.SquareProfile.Marginals

/-!
# Positive denominators and the joint conditional law
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

lemma left_pos (c : Condition) : 0 < total (leftWeight c) := by
  cases c with
  | high =>
    rw [total,show leftWeight high = (fun k : ℕ => rho 2 slope ^ k) from rfl,
      tsum_geometric_of_lt_one geometric_square.1.le geometric_square.2]
    exact inv_pos.mpr (sub_pos.mpr geometric_square.2)
  | safe => exact A₂_pos

lemma right_nonneg (c : Condition) (t h : ℕ) : 0 ≤ rightWeight c t h := by
  have hz := Real.rpow_pos_of_pos tilt_slope.odds.1 ((h:ℝ)+phase t)
  cases c with
  | high => exact hz.le
  | safe => exact mul_nonneg hz.le (U_nonneg regular_standard _)

lemma right_sum (c : Condition) (t : ℕ) : Summable (rightWeight c t) := by
  have hz := tilt_slope.odds
  cases c with
  | high =>
    simp only [show rightWeight high t = (fun h : ℕ => Z slope ^ ((h:ℝ)+phase t)) from rfl,
      odds_power]
    exact (summable_geometric_of_lt_one hz.1.le hz.2).mul_right _
  | safe =>
    obtain ⟨A,hA,ha⟩ := renewal_growth regular_standard
    apply ((geometric_quadratic hz).mul_left A).of_nonneg_of_le (right_nonneg _ _)
    intro h
    have hu : finish t h ≤ 2*h+1 := (finish_le t h).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) h])
    rw [rightWeight,odds_power,← finish_phase]
    exact (mul_le_mul (mul_le_of_le_one_right (pow_nonneg hz.1.le _) (phase_bounds t).2)
      (ha _ _ hu) (U_nonneg regular_standard _) (pow_nonneg hz.1.le _)).trans_eq (by ring)

lemma right_lower (c : Condition) (t : ℕ) : Z slope ≤ total (rightWeight c t) := by
  apply le_trans _ ((right_sum c t).le_tsum 0 (fun j _ => right_nonneg _ _ j))
  apply (phase_bounds t).1.trans
  have hu := U_lower regular_standard (finish_pos t 0)
  cases c with
  | high => simp [rightWeight]
  | safe =>
    simp only [rightWeight,Nat.cast_zero,zero_add]
    exact le_mul_of_one_le_right (Real.rpow_pos_of_pos tilt_slope.odds.1 _).le hu

def floorMass (c : Condition) := D₂ * total (leftWeight c) * Z slope

lemma floorMass_pos (c : Condition) : 0 < floorMass c :=
  mul_pos (mul_pos D₂_pos (left_pos c)) tilt_slope.odds.1

lemma prediction_lower (c : Condition) (t : ℕ) : floorMass c ≤ total (prediction c t) := by
  rw [total,prediction_total]
  exact mul_le_mul_of_nonneg_left (right_lower c t) (mul_pos D₂_pos (left_pos c)).le

lemma observed_pos (c : Condition) : ∀ᶠ t in atTop, 0 < total (observed c t) := by
  filter_upwards [(total_limit c).eventually (Ioi_mem_nhds (neg_lt_zero.mpr
    (floorMass_pos c)))] with t ht
  change -floorMass c < total (observed c t) - total (prediction c t) at ht
  linarith only [ht,prediction_lower c t]

lemma norm_prediction (c : Condition) (t : ℕ) :
    normalized (prediction c t) =
      tensor (normalized (leftWeight c)) (normalized (rightWeight c t)) := by
  funext z
  obtain ⟨k,h⟩ := z
  simp only [normalized,tensor,prediction_product,total,prediction_total]
  rw [mul_assoc,mul_assoc,mul_div_mul_left _ _ D₂_pos.ne',div_mul_div_comm]

def conditioned (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  array (t := t) (event c) z / probability 2 t (event c)

lemma norm_observed (c : Condition) (ht : 0 < t) :
    normalized (observed c t) = conditioned c t := by
  funext z
  have hu : 0 < Real.sqrt t ^ power c := by positivity
  have hv : 0 < time t := exp_pos _
  rw [normalized,total,observed_total c ht,observed,mul_div_mul_left _ _ hu.ne',
    mul_div_mul_left _ _ hv.ne',conditioned]

lemma probability_pos (c : Condition) :
    ∀ᶠ t in atTop, 0 < probability 2 t (event c) := by
  filter_upwards [observed_pos c,eventually_gt_atTop 0] with t ht hp
  have hu : 0 < Real.sqrt t ^ power c := by positivity
  have hv : 0 < time t := exp_pos _
  rw [total,observed_total c hp] at ht
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht hu.le) hv.le

theorem conditional_limit (c : Condition) :
    Tendsto (fun t => gap (conditioned c t)
      (tensor (normalized (leftWeight c)) (normalized (rightWeight c t)))) atTop (𝓝 0) := by
  have hu := (joint_limit c).const_mul (2 / floorMass c)
  rw [mul_zero] at hu
  apply small_of_abs hu
  filter_upwards [observed_pos c,eventually_gt_atTop 0] with t ht hp
  rw [abs_of_nonneg (gap_nonneg _ _),← norm_prediction,← norm_observed c hp]
  exact normalization_gap (observed_sum c t) (prediction_sum c t) (obs_nonneg c t)
    ht (floorMass_pos c) (prediction_lower c t)

end

end Collatz.SquareProfile
