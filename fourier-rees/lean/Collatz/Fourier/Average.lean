module

public import Collatz.Fourier.Coefficients
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The average over the two orientations of a pair
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

def half (x : ℝ) := (1 + phase x) / 2

lemma half_eq (x : ℝ) : half x * phase (-(x/2)) = (Real.cos (π*x) : ℂ) := by
  rw [half,div_mul_eq_mul_div,add_mul,one_mul,← phase_add,
    show x + -(x/2) = x/2 by ring,Complex.ofReal_cos,div_eq_iff (by norm_num : (2:ℂ) ≠ 0),
    mul_comm (Complex.cos _),Complex.two_cos]
  rw [add_comm]
  simp only [phase, show 2*π*(x/2)=π*x by ring,show 2*π* -(x/2)=-(π*x) by ring,
    Complex.ofReal_neg,mul_comm Complex.I]

lemma half_norm (x : ℝ) : ‖half x‖ = |Real.cos (π*x)| := by
  have e := congrArg (fun z : ℂ => ‖z‖) (half_eq x)
  simpa only [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] using e

lemma half_le (x : ℝ) : ‖half x‖ ≤ 1 := by
  rw [half_norm]
  exact Real.abs_cos_le_one _

lemma half_period (x : ℝ) (k : ℤ) : half (x+k) = half x := by
  simp only [half,phase_shift]

lemma half_apply (x y : ℝ) : phase x * half (y-x) = (phase x + phase y)/2 := by
  rw [half,← mul_div_assoc,mul_add,mul_one,← phase_add,add_sub_cancel]

end

end Collatz.Fourier
