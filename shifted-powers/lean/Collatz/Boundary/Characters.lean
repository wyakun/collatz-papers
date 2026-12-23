module

public import Collatz.Oscillation.Mean

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

/-- The convention uses a negative exponential against the phase
`phase n = bar n - n * slope`. -/
def freq (j : ℕ) : ℂ := -(j:ℂ) * (2 * π * Complex.I)
def character (j : ℕ) (x : ℝ) := Complex.exp (freq j * x)
def direction (j : ℕ) := character j (-Rates.slope)
def exponent (q : ℝ) (j : ℕ) : ℂ := (log (Z q) : ℂ) + freq j

lemma continuous_character (j : ℕ) : Continuous (character j) := by
  unfold character
  fun_prop

lemma re_freq (j : ℕ) : (freq j).re = 0 := by simp [freq]

lemma exponent_ne (hq : Tilt q) (j : ℕ) : exponent q j ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp only [exponent,Complex.add_re,Complex.ofReal_re,re_freq,add_zero,Complex.zero_re] at hh
  exact (log_neg hq.odds.1 hq.odds.2).ne hh

lemma norm_character (j : ℕ) (x : ℝ) : ‖character j x‖ = 1 := by
  rw [character,Complex.norm_exp,Complex.mul_re,re_freq]
  simp

lemma norm_direction (j : ℕ) : ‖direction j‖ = 1 := norm_character _ _

lemma character_nat (j n : ℕ) : character j n = 1 := by
  rw [character,Complex.ofReal_natCast,mul_comm,Complex.exp_nat_mul,freq,neg_mul,
    Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one,one_pow]

lemma character_phase (j n : ℕ) : character j (phase n) = direction j ^ n := by
  have h : freq j * (phase n : ℂ) =
      freq j * ((bar n : ℝ) : ℂ) + (n:ℂ) * (freq j * (-Rates.slope : ℝ)) := by
    rw [phase_form]
    push_cast
    ring
  rw [character,h,Complex.exp_add,← character,character_nat,one_mul,
    Complex.exp_nat_mul]
  rfl

lemma direction_phase (j : ℕ) : direction j = character 1 (phase j) := by
  rw [character_phase]
  unfold direction character
  rw [← Complex.exp_nat_mul]
  congr 1
  unfold freq
  push_cast
  ring

def kernel (q : ℝ) (j : ℕ) (x : ℝ) := ((Z q ^ x : ℝ) : ℂ) * character j x

lemma kernel_exp (hq : Tilt q) (j : ℕ) (x : ℝ) :
    kernel q j x = Complex.exp (exponent q j * x) := by
  rw [kernel,rpow_def_of_pos hq.odds.1,Complex.ofReal_exp,Complex.ofReal_mul,
    character,exponent,add_mul,Complex.exp_add]

lemma kernel_int (hq : Tilt q) (j : ℕ) (ha : a ≤ 1) :
    ∫ x in Set.Ioc a (1:ℝ), kernel q j x =
      (Z q - kernel q j a) / exponent q j := by
  have h : kernel q j 1 = Z q := by
    have hc : character j 1 = 1 := by simpa using character_nat j 1
    rw [kernel,hc,rpow_one,mul_one]
  rw [← intervalIntegral.integral_of_le ha]
  simp_rw [kernel_exp hq]
  rw [integral_exp_mul_complex (exponent_ne hq j),← kernel_exp hq,h]

lemma wave_transform (hq : Tilt q) (j : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∫ x, (wave q u x : ℂ) * character j x ∂uniformLaw) =
      kernel q j u / (-exponent q j) := by
  have he (x : ℝ) : (wave q u x : ℂ) * character j x =
      kernel q j x * ((Z q:ℂ) / (1-Z q)) + (Set.Ioi u).indicator (kernel q j) x := by
    rw [wave_eq,Set.indicator,Set.indicator,kernel]
    split <;> push_cast <;> ring
  have hc : Continuous (kernel q j) := by
    simp_rw [funext (kernel_exp hq j)]
    fun_prop
  have h : Integrable (kernel q j) (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi : Set.Ioi u ∩ Set.Ioc 0 1 = Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans_lt h.1,h.2⟩⟩
  have h0 : kernel q j 0 = 1 := by simp [kernel,character]
  simp_rw [he]
  rw [uniformLaw,integral_Ico_eq_integral_Ioc,
    integral_add (h.mul_const _) (h.indicator measurableSet_Ioi),integral_mul_const,
    integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hi,
    kernel_int hq j zero_le_one,kernel_int hq j hu',h0]
  have hZ : (1:ℂ) - Z q ≠ 0 := by exact_mod_cast hq.odds.compl.1.ne'
  have hn := exponent_ne hq j
  field_simp
  ring

end

end Collatz.Boundary
