module

public import Weights.Test
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! All numerical bounds on irrational constants used in the finite verification. The exponent 41/84 allows integer comparisons. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid
def den : ℕ := 10^9
def val : ℕ := 10^8
def pu : ℕ := 630929755
def gu : ℕ := 369070248
def rhoN : ℕ := 1584962499
def rho : ℝ := (Rates.slope)⁻¹
def A : ℝ := 8/25
def B : ℝ := 29/25

lemma den_pos : (0:ℝ) < den := by norm_num [den]
lemma val_pos : (0:ℝ) < val := by norm_num [val]
lemma width :
    (630929752:ℝ)/10^9 < Rates.slope ∧ Rates.slope < (pu:ℝ)/den := by
  norm_num only [Rates.slope,pu,den,Nat.cast_pow,Nat.cast_ofNat]
  rw [lt_div_iff₀ log3pos,div_lt_iff₀ log3pos]
  constructor <;> linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9]

lemma gamma_le : 1-Rates.slope ≤ (gu:ℝ)/den := by
  norm_num only [gu,den,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [width.1]

lemma rho_eq : rho = log 3 / log 2 := by rw [rho,Rates.slope,inv_div]

lemma rho_low : (rhoN:ℝ) / den ≤ rho := by
  rw [rho_eq,le_div_iff₀ log2pos]
  norm_num only [rhoN,den,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [log_two_lt_d9,log_three_gt_d9]

set_option maxRecDepth 3000 in
lemma P_upper : 84 * P < 41 * log 3 := by
  have h₁ : 0 < ((rhoN:ℝ) / den -1) := by norm_num [rhoN,den]
  have h₂ : 1 < ((rhoN:ℝ) / den -1)^84 * 3^41 := by norm_num [rhoN,den]
  have hr : rho-1 = (1-Rates.slope)/Rates.slope := by
    rw [rho,sub_div,div_self slope_bias.1.ne',one_div]
  have h₃ : (1:ℝ) < (rho-1)^84 * (3:ℝ)^41 := by
    refine lt_of_lt_of_le h₂ ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁.le (sub_le_sub_right rho_low 1) 84)
      (by positivity)
  rw [hr] at h₃
  have hp := slope_bias.1
  have hg := slope_bias.compl.1
  have h := log_pos h₃
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_div hg.ne' hp.ne'] at h
  push_cast at h
  unfold P
  linarith only [h]

lemma p_upper : p < 41/84 := by
  rw [p,div_lt_iff₀ log3pos]
  linarith only [P_upper]

lemma capacity : B ≤ A+2*(1-Rates.slope)*B := by
  have h := width.2
  norm_num [pu,den] at h
  unfold A B
  linarith

lemma room :
    A + p/3 + 1/500 ≤ 2*B*Rates.slope*(128/385) := by
  unfold A B
  linarith only [width.1,p_upper]

lemma one_cost (x : ℝ) (h : 1 ≤ x) {u : ℝ} (hu : 0 ≤ u)
    (he : x^41 ≤ u^84) : x ^ p ≤ u := by
  apply (pow_le_pow_iff_left₀ (rpow_nonneg (by linarith : 0 ≤ x) p) hu
    (by decide : (84:ℕ) ≠ 0)).mp
  rw [← rpow_mul_natCast (by linarith)]
  apply le_trans _ he
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le h
  push_cast
  linarith only [p_upper]

lemma tilt_false : price theta * ((2:ℝ)⁻¹) ^ p = 1-Rates.slope := by
  rw [price_eq,inv_rpow (by norm_num),← rpow_neg (by norm_num),← rpow_add (by norm_num),
    ← neg_add,← critical_eq,← price_eq,crit_price]

lemma tilt_true : price theta * ((3:ℝ)/2)^p = Rates.slope := by
  have hv : (3:ℝ)^p = Rates.slope/(1-Rates.slope) := by
    rw [rpow_def_of_pos (by norm_num),p,mul_div_cancel₀ _ log3pos.ne',P,exp_sub,
      exp_log slope_bias.1,exp_log slope_bias.compl.1]
  rw [show (3:ℝ)/2 = 2⁻¹*3 by ring, mul_rpow (by norm_num) (by norm_num),← mul_assoc,
    tilt_false,hv,mul_div_cancel₀ _ slope_bias.compl.1.ne']

end Grid

end
end Collatz.Weights
