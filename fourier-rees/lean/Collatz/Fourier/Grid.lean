module

public import Collatz.Fourier.Kernel

/-!
# A probability distribution on a shifted finite grid
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

variable {F : ℕ}

def cell (F : ℕ) (x : ℝ) (j : ℕ) := kernel F (x - j/F)

lemma row_sum {a b : ℕ} (ha : a < F) (hb : b < F) (x : ℝ) :
    (∑ j ∈ range F, phase (((a:ℝ)-b)*(x-j/F))) =
      if a=b then (F:ℂ) else 0 := by
  have hh (j : ℕ) : phase (((a:ℝ)-b)*(x-j/F)) =
      phase (((a:ℝ)-b)*x) * phase (j*(((b:ℝ)-a)/F)) := by
    rw [← phase_add]
    congr 1
    ring
  simp_rw [hh]
  rw [← mul_sum,ortho hb ha]
  by_cases he : a=b
  · simp [he]
  simp [he,Ne.symm he]

lemma total_square (F : ℕ) (x : ℝ) :
    (∑ j ∈ range F, ‖series F (x-j/F)‖^2) = (F:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [square]
  rw [sum_comm]
  trans ∑ a ∈ range F, (F:ℂ)
  · refine sum_congr rfl ?_
    intro a ha
    rw [sum_comm]
    trans ∑ b ∈ range F, if a=b then (F:ℂ) else 0
    · exact sum_congr rfl (fun b hb => row_sum (mem_range.mp ha) (mem_range.mp hb) x)
    simp [ha]
  simp [sq]

lemma cell_nonneg (F j : ℕ) (x : ℝ) : 0 ≤ cell F x j := kernel_nonneg _ _

theorem total (hF : 0 < F) (x : ℝ) : ∑ j ∈ range F, cell F x j = 1 := by
  simp only [cell,kernel,div_eq_mul_inv _ ((F:ℝ)^2),← sum_mul,total_square,mul_inv_cancel₀ (by positivity : (F:ℝ)^2 ≠ 0)]

end

end Collatz.Fourier
