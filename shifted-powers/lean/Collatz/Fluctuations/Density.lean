module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Standard normal density and a fixed integrable majorant
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Real

noncomputable section

open MeasureTheory

/-- The standard normal probability density. -/
def phi (x : ℝ) := (√(2*π))⁻¹ * exp (-x^2/2)

lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

@[fun_prop] lemma phi_continuous : Continuous phi := by unfold phi; fun_prop

theorem phi_int : Integrable phi := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ)/2)).const_mul (√(2*π))⁻¹
  convert h using 2
  unfold phi
  congr 2
  ring

theorem phi_integral : (∫ x, phi x) = 1 := by
  simp only [phi,show ∀ x : ℝ, -x^2/2 = -(1/2:ℝ)*x^2 by intro; ring]
  rw [integral_const_mul,integral_gaussian,show π/(1/2) = 2*π by ring,inv_mul_cancel₀
    (by positivity)]

def envelope (x : ℝ) := (√(2*π))⁻¹ * exp (1/2) * exp (-(1/4:ℝ)*x^2)

lemma envelope_int : Integrable envelope :=
  (integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ)/4)).const_mul _

lemma envelope_nn (x : ℝ) : 0 ≤ envelope x := by unfold envelope; positivity

theorem phi_close {x y : ℝ} (h : |y-x| ≤ 1) : phi y ≤ envelope x := by
  unfold phi envelope
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hh : (y-x)^2 ≤ 1 := by nlinarith [sq_abs (y-x),abs_nonneg (y-x)]
  nlinarith [sq_nonneg (2*y-x)]

end

end Collatz.Fluctuations
