module

public import Collatz.Boundary.Fourier

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

def twist (d j t : ℕ) := (scaled d t : ℂ) * direction j ^ t

lemma projected (hd : 2 ≤ d) (j : ℕ) (L : ℂ →L[ℝ] ℝ) :
    Tendsto (avg fun i => L (twist d j (i+1))) atTop (𝓝 (L (transform d j))) := by
  let f (x : ℝ) := (profile d x : ℂ) * character j x
  have hi : Integrable f uniformLaw := by
    by_contra h
    exact transform_ne hd j (integral_undef h)
  have ha : Averaged fun x => L (f x) := by
    apply averaged (M := ‖L‖ * (factorL d / factorA d * ceiling d))
    · intro x hx
      rw [← Real.norm_eq_abs]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hp : 0 < profile d x := mul_pos (highCurve_pos hd _) (curve_pos hd _)
      simpa only [f,norm_mul,norm_character,mul_one,Complex.norm_real,
        norm_of_nonneg hp.le] using (profile_bounds hd hx.1 hx.2.le).2
    · filter_upwards [curve_ae hd] with x hx
      have hp : ContinuousAt (profile d) x := (highCurve_continuous hd).continuousAt.mul hx
      exact L.continuous.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp hp).mul
        (continuous_character j).continuousAt)
  have he : Tendsto (fun t => twist d j t - f (phase t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [twist,f,← character_phase,← sub_mul,norm_mul,norm_character,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (scaled_survival hd)
  have hh := (L.continuous.tendsto 0).comp he
  simp only [Function.comp_def,map_sub,map_zero] at hh
  have ht := avg_transfer hh ha
  rw [L.integral_comp_comm hi] at ht
  exact ht

lemma twisted_average (hd : 2 ≤ d) (j : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, twist d j (i+1)) / (n:ℂ))
      atTop (𝓝 (transform d j)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (projected hd j Complex.reCLM)
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp (projected hd j Complex.imCLM)
  have h := hr.add (hi.mul_const Complex.I)
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,avg,← Complex.re_sum,← Complex.im_sum,
    ← Complex.div_ofReal_re,← Complex.div_ofReal_im,Complex.re_add_im,Complex.ofReal_natCast]

end

end Collatz.Boundary
