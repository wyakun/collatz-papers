module

public import Collatz.Boundary.Main

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}


def curveCoeff (d j : ℕ) := ∫ x, (curve d x : ℂ)*character j x ∂uniformLaw

lemma curve_int (hd : 2 ≤ d) : Integrable (curve d) uniformLaw := by
  have h := (curve_mono hd).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  exact ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h.1).mono_set Set.Ico_subset_Icc_self

lemma char_int (j : ℕ) : Integrable (character j) uniformLaw :=
  (continuous_character j).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma curve_char (hd : 2 ≤ d) (j : ℕ) :
    Integrable (fun x => (curve d x:ℂ)*character j x) uniformLaw :=
  (curve_int hd).ofReal.mul_bdd (continuous_character j).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_character j x).le)

theorem curveCoeff_zero (hd : 2 ≤ d) : 0 < (curveCoeff d 0).re := by
  have h := integral_mono (μ := uniformLaw) (integrable_const (base d)) (curve_int hd)
    (fun x => (curve_bounds hd x).1)
  rw [integral_const,probReal_univ,one_smul] at h
  rw [curveCoeff,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm (curve_char hd 0)]
  simpa [character,freq] using (base_pos hd).trans_le h

variable {j : ℕ}

lemma freq_ne (hj : 0 < j) : freq j ≠ 0 := by
  unfold freq
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hj.ne'))
    (mul_ne_zero (by exact_mod_cast (by positivity : 2*π ≠ 0)) Complex.I_ne_zero)

lemma char_tail (hj : 0 < j) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∫ x, (Set.Ioi u).indicator (character j) x ∂uniformLaw) =
      (1-character j u) / freq j := by
  have hi : Set.Ioi u ∩ Set.Ioc 0 1 = Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans_lt h.1,h.2⟩⟩
  have hc : character j 1 = 1 := by simpa using character_nat j 1
  rw [uniformLaw,integral_Ico_eq_integral_Ioc,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,hi,← intervalIntegral.integral_of_le hu']
  simp only [character]
  rw [integral_exp_mul_complex (freq_ne hj),← character,hc]

lemma char_zero (hj : 0 < j) : (∫ x, character j x ∂uniformLaw) = 0 := by
  rw [uniformLaw,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [character]
  rw [integral_exp_mul_complex (freq_ne hj),← character,show character j 1 = 1 by
    simpa using character_nat j 1]
  simp

theorem curveCoeff_jumps (hd : 2 ≤ d) (hj : 0 < j) :
    freq j * curveCoeff d j =
      ∑' i, (jumps d i:ℂ) * (1-character j (tau i)) := by
  let f (i : ℕ) (x : ℝ) := (jumps d i:ℂ) * (Set.Ioi (tau i)).indicator (character j) x
  have hi (i : ℕ) : Integrable (f i) uniformLaw :=
    ((char_int j).indicator measurableSet_Ioi).const_mul _
  have hs : Summable fun i => ∫ x, ‖f i x‖ ∂uniformLaw := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => _root_.norm_nonneg _)) ?_
      (jumps_sum hd)
    intro i
    have hh (x : ℝ) : ‖f i x‖ ≤ jumps d i := by
      simp only [f,norm_mul,Complex.norm_of_nonneg (jumps_nn hd i),Set.indicator]
      split
      · rw [norm_character,mul_one]
      · simpa using jumps_nn hd i
    simpa using integral_mono (hi i).norm (integrable_const (jumps d i)) hh
  have he (x : ℝ) : (curve d x:ℂ)*character j x - (base d:ℂ)*character j x = ∑' i, f i x := by
    rw [curve,Complex.ofReal_add,add_mul,add_sub_cancel_left,step,Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro i
    simp only [f,Set.indicator,Set.mem_Ioi]
    split <;> simp
  have he' := integral_congr_ae (μ := uniformLaw) (Eventually.of_forall he)
  rw [integral_sub (curve_char hd j) ((char_int j).const_mul _),integral_const_mul,
    char_zero hj,mul_zero,sub_zero,← integral_tsum_of_summable_integral_norm hi hs] at he'
  rw [curveCoeff,he',← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold f
  rw [integral_const_mul,char_tail hj (tau_mem _).1.le (tau_mem _).2.le,mul_left_comm,
    mul_div_cancel₀ _ (freq_ne hj)]

lemma direction_not_one (hj : 0 < j) : (direction j).re < 1 := by
  have hp := phase_pos j
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp)
    (mul_lt_of_lt_one_right pi_pos (phase_lt_one hj))
  rw [direction_phase,character,Complex.exp_re]
  simp only [Complex.mul_re,re_freq,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  rw [show (freq 1 * (phase j:ℂ)).im = -(2*(π*phase j)) by simp [freq]; ring,
    cos_neg,cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (π*phase j)]

theorem curveCoeff_sign (hd : 2 ≤ d) (hj : 0 < j) :
    0 < (freq j * curveCoeff d j).re := by
  have hs : Summable fun i => (jumps d i:ℂ) * (1-character j (tau i)) := by
    refine Summable.of_norm_bounded ((jumps_sum hd).mul_right 2) (fun i => ?_)
    rw [norm_mul,Complex.norm_of_nonneg (jumps_nn hd _)]
    apply mul_le_mul_of_nonneg_left _ (jumps_nn hd _)
    simpa [norm_character,one_add_one_eq_two] using norm_sub_le (1:ℂ) (character j (tau i))
  rw [curveCoeff_jumps hd hj,Complex.re_tsum hs]
  refine (Complex.hasSum_re hs.hasSum).summable.tsum_pos ?_ 0 ?_
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re]
    intro i
    exact mul_nonneg (jumps_nn hd _) (sub_nonneg.mpr
      ((Complex.re_le_norm _).trans_eq (norm_character j _)))
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.one_re,tau,zero_add,
      character_phase,pow_one]
    exact mul_pos (jumps_pos hd _) (sub_pos.mpr (direction_not_one hj))

theorem curveCoeff_ne (hd : 2 ≤ d) (j : ℕ) : curveCoeff d j ≠ 0 := by
  intro h
  cases j with
  | zero => simpa [h] using curveCoeff_zero hd
  | succ i => simpa [h] using curveCoeff_sign hd (Nat.succ_pos i)

end

end Collatz.Boundary
