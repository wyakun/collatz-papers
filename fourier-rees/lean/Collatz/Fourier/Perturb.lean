module

public import Collatz.Fourier.Sample

/-!
# Moving a finite absolute Fourier sum

The change is quadratic in the frequency radius. This bound is independent
of the size of the support and of its smallest atom.
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped Real

noncomputable section

lemma phase_distance (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 2 * π * |x-y| := by
  rw [show phase x - phase y = (phase (x-y)-1) * phase y by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel],
    norm_mul,phase_norm,mul_one,chord]
  apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
  rw [abs_mul,abs_of_pos Real.pi_pos,mul_assoc]

lemma card_band (n : ℕ) : (band (n+1)).card ≤ 2*n := by
  have h : (0:ℤ) ∈ Ioo (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) := mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [band,card_erase_of_mem h,Int.card_Ioo]
  omega

lemma band_radius {k : ℤ} {n : ℕ} (hk : k ∈ band (n+1)) : |(k:ℝ)| ≤ n := by
  rw [band,mem_erase,mem_Ioo] at hk
  exact_mod_cast (show |k| ≤ (n:ℤ) by rw [abs_le]; constructor <;> omega)

namespace Sample

variable {I : Type*} (P : Sample I) {x y : I → ℝ} {z : ℝ}

theorem move_transform (h : ∀ i ∈ P.labels, |y i-x i| ≤ z) (k : ℤ) :
    ‖P.transform x k - P.transform y k‖ ≤ 2*π*|(k:ℝ)| * z := by
  rw [transform,transform,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← P.mean_const (2*π*|(k:ℝ)| * z),mean]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (P.nonneg _ hi)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _ hi)
  apply (phase_distance _ _).trans
  rw [← mul_sub,abs_mul,abs_sub_comm (x i),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (by positivity)

theorem move_error (h : ∀ i ∈ P.labels, |y i-x i| ≤ z) (hz : 0 ≤ z)
    {n : ℕ} {R : ℝ} (hn : (n:ℝ) ≤ R) :
    P.error x (n+1) ≤ P.error y (n+1) + 4*π*R^2*z := by
  have hr := (Nat.cast_nonneg (α:=ℝ) n).trans hn
  have hc : ((band (n+1)).card:ℝ) ≤ 2*R :=
    (show ((band (n+1)).card:ℝ) ≤ 2*(n:ℝ) by exact_mod_cast card_band n).trans
      (by linarith)
  calc
    _ ≤ ∑ k ∈ band (n+1), (‖P.transform y k‖ + 2*π*R*z) := by
      apply sum_le_sum
      intro k hk
      rw [add_comm,← sub_le_iff_le_add]
      exact (norm_sub_norm_le _ _).trans ((P.move_transform h k).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((band_radius hk).trans hn) (by positivity)) hz))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,error]
      apply add_le_add le_rfl
      convert mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*π*R*z by positivity) using 1
      ring

lemma error_mono {F G : ℕ} (h : F ≤ G) (x : I → ℝ) : P.error x F ≤ P.error x G := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [band,mem_erase,mem_Ioo] at hk ⊢
    exact ⟨hk.1, by omega, by omega⟩
  exact fun _ _ _ => norm_nonneg _

end Sample

end

end Collatz.Fourier
