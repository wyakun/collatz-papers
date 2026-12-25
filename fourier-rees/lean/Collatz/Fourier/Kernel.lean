module

public import Collatz.Fourier.Phase

/-!
# The finite Fejér kernel, its tail and its Fourier expansion
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

variable {F : ℕ}

def series (F : ℕ) (x : ℝ) := ∑ a ∈ range F, phase (a*x)

def kernel (F : ℕ) (x : ℝ) := ‖series F x‖^2 / (F:ℝ)^2

lemma kernel_nonneg (F : ℕ) (x : ℝ) : 0 ≤ kernel F x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma series_geom (F : ℕ) (x : ℝ) :
    series F x * (phase x - 1) = phase x ^ F - 1 := by
  simp only [series,phase_nat,geom_sum_mul]

lemma series_norm (F : ℕ) (x : ℝ) :
    ‖series F x‖ * ‖phase x - 1‖ ≤ 2 := by
  rw [← norm_mul,series_geom]
  refine (norm_sub_le _ _).trans ?_
  simp [norm_pow]
  norm_num

lemma tail {η x : ℝ} (hF : 0 < F) (hp : 0 < η)
    (hl : η ≤ |x|) (hu : |x| ≤ 1-η) :
    kernel F x ≤ 1 / (4 * F^2 * η^2) := by
  have h : ‖series F x‖ * (2*η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (chord_lower hp hl hu) (norm_nonneg (series F x))
    linarith [series_norm F x]
  have e := pow_le_pow_left₀ (by positivity) h 2
  unfold kernel
  field_simp
  nlinarith only [e]

lemma square (F : ℕ) (x : ℝ) :
    (↑(‖series F x‖^2) : ℂ) =
      ∑ a ∈ range F, ∑ b ∈ range F, phase (((a:ℝ)-b)*x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj,series,map_sum,sum_mul]
  simp only [mul_sum,sub_mul,phase_sub]

lemma ortho {a b : ℕ} (ha : a < F) (hb : b < F) :
    (∑ j ∈ range F, phase (j*(((a:ℝ)-b)/F))) = if a=b then (F:ℂ) else 0 := by
  split
  · rename_i he
    simp [he]
  rename_i he
  have hp : (0:ℝ) < F := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hn : phase (((a:ℝ)-b)/F) ≠ 1 := by
    apply phase_ne_one
    · exact abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) hp.ne')
    rw [abs_div,abs_of_pos hp,div_lt_one hp,abs_lt]
    have h₁ : (a:ℝ) < F := by exact_mod_cast ha
    have h₂ : (b:ℝ) < F := by exact_mod_cast hb
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hn)
  rw [← series,series_geom,← phase_nat,mul_div_cancel₀ _ hp.ne']
  have hv := phase_int ((a:ℤ)-b)
  push_cast at hv
  rw [hv,sub_self]

end

end Collatz.Fourier
