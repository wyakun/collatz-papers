module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Field.GeomSum

/-!
# The real argument character and its distance from one
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ↑(2 * π * x))

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, Complex.ofReal_neg,neg_mul]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_nat (n : ℕ) (x : ℝ) : phase (n*x) = phase x ^ n := by
  simp only [phase, ← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

@[simp] lemma phase_int (k : ℤ) : phase k = 1 := by
  simp only [phase,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  rw [show Complex.I * (2 * (π:ℂ) * k) = k*(2*π*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma phase_shift (x : ℝ) (k : ℤ) : phase (x+k) = phase x := by
  rw [phase_add,phase_int,mul_one]

lemma chord (x : ℝ) : ‖phase x - 1‖ = 2 * |Real.sin (π * x)| := by
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*x/2=π*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma sin_half {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) :
    2*x ≤ Real.sin (π*x) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx)
    (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
  rwa [← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at h

lemma chord_lower {η x : ℝ} (_hp : 0 < η) (hl : η ≤ |x|) (hu : |x| ≤ 1-η) :
    4 * η ≤ ‖phase x - 1‖ := by
  have ha : |Real.sin (π*x)| = |Real.sin (π*|x|)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,Real.sin_neg,abs_neg]
  rw [chord,ha]
  suffices 2*η ≤ Real.sin (π*|x|) by linarith [le_abs_self (Real.sin (π*|x|))]
  by_cases h : |x| ≤ 1/2
  · linarith [sin_half (abs_nonneg x) h]
  have e := sin_half (show 0 ≤ 1-|x| by linarith) (by linarith)
  rw [mul_sub π,mul_one,Real.sin_pi_sub] at e
  linarith

lemma phase_ne_one {x : ℝ} (hx : 0 < |x|) (ht : |x| < 1) : phase x ≠ 1 := by
  have e := chord_lower (lt_min hx (sub_pos.mpr ht)) (min_le_left _ _)
    (by linarith [min_le_right |x| (1-|x|)])
  intro h
  rw [h,sub_self,norm_zero] at e
  linarith [lt_min hx (sub_pos.mpr ht)]

end

end Collatz.Fourier
