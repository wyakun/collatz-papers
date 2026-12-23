module

public import Collatz.Oscillation.Atoms
public import Collatz.Oscillation.Empirical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {q z u : ℝ} {d : ℕ}

lemma exp_integral (hz : Bias z) (ha : a ≤ 1) :
    ∫ x in Set.Ioc a (1:ℝ), z ^ x = (z^a-z) / log (1/z) := by
  have hl := log_neg hz.1 hz.2
  rw [← intervalIntegral.integral_of_le ha,one_div,log_inv]
  have he (x : ℝ) : z^x = exp (x*log z) := by rw [rpow_def_of_pos hz.1,mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_right exp hl.ne,integral_exp,one_mul,exp_log hz.1,
    smul_eq_mul]
  ring

def wave (q u x : ℝ) := Z q ^ x * switch q u x

lemma wave_eq (q u x : ℝ) : wave q u x =
    Z q ^ x * (Z q/(1-Z q)) + (Set.Ioi u).indicator (fun t : ℝ => Z q ^ t) x := by
  simp [wave,switch,mul_add,mul_ite,Set.indicator]

lemma wave_int (hq : Tilt q) (u : ℝ) :
    Integrable (wave q u) uniformLaw := by
  have h : Integrable (fun x : ℝ => Z q^x) uniformLaw :=
    (continuous_const_rpow hq.odds.1.ne').integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  simp_rw [show wave q u = _ from funext (wave_eq q u)]
  exact (h.mul_const _).add (h.indicator measurableSet_Ioi)

lemma wave_integral (hq : Tilt q) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∫ x, wave q u x ∂uniformLaw = Z q^u / log (1 / Z q) := by
  have h : Integrable (fun x : ℝ => Z q^x) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    (continuous_const_rpow hq.odds.1.ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi : Set.Ioi u ∩ Set.Ioc 0 1 = Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans_lt h.1,h.2⟩⟩
  rw [uniformLaw,integral_Ico_eq_integral_Ioc,show wave q u = _ from funext (wave_eq q u),
    integral_add (h.mul_const _) (h.indicator measurableSet_Ioi),integral_mul_const,
    integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hi,
    exp_integral hq.odds zero_le_one,exp_integral hq.odds hu',rpow_zero]
  have hc := hq.odds.compl.1
  rw [div_mul_div_comm,mul_comm _ (Z q),mul_div_mul_right _ _ hc.ne',← add_div,add_sub_cancel]

def atomTerm (d n : ℕ) (x : ℝ) := massAt (bias d) n * wave (bias d) (phase n) x

lemma term_integrable (hd : 2 ≤ d) (n : ℕ) :
    Integrable (atomTerm d n) uniformLaw :=
  (wave_int (bias_tilt hd) _).const_mul _

lemma term_integral (hd : 2 ≤ d) (n : ℕ) :
    (∫ x, atomTerm d n x ∂uniformLaw) =
      massAt (bias d) n * Z (bias d)^phase n / log (1 / Z (bias d)) := by
  unfold atomTerm
  rw [integral_const_mul,wave_integral (bias_tilt hd) (phase_pos _).le (phase_lt _),mul_div_assoc]

lemma series_integral (hd : 2 ≤ d) :
    ∫ x, (∑' n, atomTerm d n x) ∂uniformLaw =
      (∑' n, massAt (bias d) n * Z (bias d)^phase n) / log (1 / Z (bias d)) := by
  have ht := bias_tilt hd
  have h (n : ℕ) (x : ℝ) : ‖atomTerm d n x‖ = atomTerm d n x :=
    Real.norm_of_nonneg (mul_nonneg (massAt_nonneg ht _)
      (mul_nonneg (rpow_pos_of_pos ht.odds.1 _).le (switch_pos ht _ _).le))
  have hs : Summable fun n => ∫ x, ‖atomTerm d n x‖ ∂uniformLaw := by
    simp only [h,term_integral hd]
    exact (transformed_sum hd).div_const _
  rw [← integral_tsum_of_summable_integral_norm (term_integrable hd) hs]
  simp only [term_integral hd,tsum_div_const]

lemma profile_series (hd : 2 ≤ d) (h : x ≤ 1) :
    profile d x = factorL d * anchor d * ∑' n, atomTerm d n x := by
  rw [profile,curve_eq hd h,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [jump,atomTerm,wave]
  have ha := factorA_pos hd
  field_simp

theorem mean_formula (hd : 2 ≤ d) :
    (∫ x, profile d x ∂uniformLaw) =
      factorL d / log (1 / Z (bias d)) * ∫ x, Z (bias d)^x ∂atoms d := by
  have he : profile d =ᵐ[uniformLaw] fun x => factorL d * anchor d * ∑' n, atomTerm d n x :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ hx => profile_series hd hx.2.le
  rw [integral_congr_ae he,integral_const_mul,series_integral hd,integral_atoms hd]
  ring

theorem cesaro (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, scaled d (i+1)) / N) atTop
      (𝓝 (factorL d / log (1 / Z (bias d)) * ∫ x, Z (bias d)^x ∂atoms d)) := by
  rw [← mean_formula hd]
  exact scaled_mean hd

end

end Collatz.Oscillation
