module

public import Collatz.Fourier.Sample

/-!
# Controlling the expected mass from a sum of low frequencies
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace Sample

variable {I : Type*} (P : Sample I) (y : I → ℝ) {F : ℕ}

lemma row_error {a : ℕ} (ha : a ∈ range F) :
    ‖(∑ b ∈ range F, P.transform y (a-b)) - 1‖ ≤ P.error y F := by
  have eq := sum_erase_eq_sub (f := fun b : ℕ => P.transform y (a-b)) ha
  rw [sub_self,transform_zero] at eq
  rw [← eq]
  apply (norm_sum_le _ _).trans
  let g := fun b : ℕ => (a:ℤ)-b
  have inj : Set.InjOn g ((range F).erase a) := by
    intro b _ c _ he
    unfold g at he
    omega
  unfold error
  rw [← sum_image (f := fun k => ‖P.transform y k‖) inj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
  intro k hk
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
  simp only [band,mem_erase,mem_Ioo,g]
  simp only [mem_range,mem_erase] at ha hb
  omega

lemma expected_square (F : ℕ) :
    (P.mean (fun i => ‖series F (y i)‖^2) : ℂ) =
      ∑ a ∈ range F, ∑ b ∈ range F, P.transform y (a-b) := by
  simp only [mean,Complex.ofReal_sum,Complex.ofReal_mul,square,mul_sum,transform,
    Int.cast_sub,Int.cast_natCast]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma square_error (F : ℕ) :
    |P.mean (fun i => ‖series F (y i)‖^2) - F| ≤ F * P.error y F := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_natCast,
    expected_square]
  have e : ∑ _a ∈ range F, (1:ℂ) = F := by simp
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (s := range F) (g := fun _ => P.error y F)
    fun _ ha => P.row_error y ha).trans ?_)
  simp

lemma kernel_error (hF : 0 < F) :
    |P.mean (fun i => kernel F (y i)) - 1/F| ≤ P.error y F / F := by
  unfold kernel
  rw [mean_div, show (1:ℝ)/F=(F:ℝ)/F^2 by field_simp, ← sub_div, abs_div,
    abs_of_pos (by positivity : 0 < (F:ℝ)^2)]
  refine (div_le_div_of_nonneg_right (P.square_error y F) (sq_nonneg _)).trans_eq ?_
  field_simp

end Sample

end

end Collatz.Fourier
