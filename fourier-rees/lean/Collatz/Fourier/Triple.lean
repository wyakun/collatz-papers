module

public import Collatz.Fourier.Perturb

/-!
# Tripling a coordinate on a finite sample

A fixed offset and a pointwise integral correction do not affect the
absolute sums. The retained frequencies become a subset of the old band.
-/

@[expose] public section

namespace Collatz.Fourier.Sample

open Finset

noncomputable section

variable {ι : Type*} {P : Sample ι} {x y : ι → ℝ} {c : ℝ}

theorem triple_transform (he : ∀ i ∈ P.labels, ∃ z : ℤ, 3 * y i = x i + c + z)
    (k : ℤ) : ‖P.transform x k‖ = ‖P.transform y (3*k)‖ := by
  have eq : P.transform y (3*k) = P.transform (fun i => x i + c) k := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨z,hz⟩ := he i hi
    simp only [Int.cast_mul,Int.cast_ofNat]
    rw [show 3*(k:ℝ)*y i = k*(x i + c) + ((k*z:ℤ):ℝ) by
      rw [Int.cast_mul,← mul_add,← hz]; ring,phase_shift]
  rw [eq,transform_shift,norm_mul,phase_norm,mul_one]

theorem triple_error (he : ∀ i ∈ P.labels, ∃ z : ℤ, 3 * y i = x i + c + z)
    {F G : ℕ} (h : 3*F ≤ G) : P.error x (F+1) ≤ P.error y (G+1) := by
  have hi : Set.InjOn (fun k : ℤ => 3*k) (↑(band (F+1))) := by
    intro a _ b _ e
    change 3*a = 3*b at e
    omega
  calc
    _ = ∑ k ∈ (band (F+1)).image (fun k : ℤ => 3*k), ‖P.transform y k‖ := by
      rw [sum_image hi]
      exact sum_congr rfl fun k _ => triple_transform he k
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
        rw [band,mem_erase,mem_Ioo] at hk ⊢
        exact ⟨by omega,by omega,by omega⟩
      · exact fun _ _ _ => norm_nonneg _

end

end Collatz.Fourier.Sample
