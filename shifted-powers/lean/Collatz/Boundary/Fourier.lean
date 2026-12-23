module

public import Collatz.Boundary.Characters
public import Collatz.Boundary.Renewal

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

def point (d j : ℕ) := (exp (rate d) : ℂ) * direction j

lemma norm_point (d j : ℕ) : ‖point d j‖ = exp (rate d) := by
  rw [point,norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le,norm_direction,mul_one]

def transform (d j : ℕ) := ∫ x, (profile d x : ℂ) * character j x ∂uniformLaw

lemma term_transform (hd : 2 ≤ d) (n j : ℕ) :
    (∫ x, (atomTerm d n x : ℂ) * character j x ∂uniformLaw) =
      (positiveMass (1/2) n : ℂ) * point d j ^ n / (-exponent (bias d) j) := by
  unfold atomTerm
  simp_rw [Complex.ofReal_mul,mul_assoc]
  rw [integral_const_mul,wave_transform (bias_tilt hd) j (phase_pos _).le (phase_lt _),
    ← mul_div_assoc,kernel,← mul_assoc,← Complex.ofReal_mul,weighted_eq hd,
    character_phase,point,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

theorem transform_eq (hd : 2 ≤ d) (j : ℕ) :
    transform d j = ((factorL d * anchor d : ℝ) : ℂ) *
      (fairSeries (point d j) / (-exponent (bias d) j)) := by
  let f (n : ℕ) (x : ℝ) := (atomTerm d n x : ℂ) * character j x
  have he : (fun x => (profile d x : ℂ) * character j x) =ᵐ[uniformLaw]
      fun x => ((factorL d * anchor d : ℝ) : ℂ) * ∑' n, f n x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
    dsimp [f]
    rw [profile_series hd hx.2.le,Complex.ofReal_mul,Complex.ofReal_tsum,tsum_mul_right,mul_assoc]
  have hi (n : ℕ) : Integrable (f n) uniformLaw :=
    (term_integrable hd n).ofReal.mul_bdd (continuous_character j).aestronglyMeasurable
      (Eventually.of_forall (fun x => (norm_character j x).le))
  have hn (n : ℕ) (x : ℝ) : ‖f n x‖ = atomTerm d n x := by
    have ht := bias_tilt hd
    rw [show f n x = _ from rfl,norm_mul,norm_character,mul_one,Complex.norm_real]
    exact norm_of_nonneg (mul_nonneg (massAt_nonneg ht _)
      (mul_nonneg (rpow_pos_of_pos ht.odds.1 _).le (switch_pos ht _ _).le))
  have hs : Summable fun n => ∫ x, ‖f n x‖ ∂uniformLaw := by
    simp only [hn,term_integral hd]
    exact (transformed_sum hd).div_const _
  rw [transform,integral_congr_ae he,integral_const_mul,← integral_tsum_of_summable_integral_norm hi hs]
  simp only [f,term_transform hd,tsum_div_const,fairSeries]

theorem transform_ne (hd : 2 ≤ d) (j : ℕ) : transform d j ≠ 0 := by
  rw [transform_eq hd]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (factorL_pos hd) (anchor_pos hd)).ne')
    (div_ne_zero (fair_ne_zero hd (norm_point d j).le) (neg_ne_zero.mpr (exponent_ne (bias_tilt hd) j)))

end

end Collatz.Boundary
