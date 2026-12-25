module

public import Collatz.Fourier.Inversion

/-!
# A character on a product of two cyclic groups
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

lemma pair_inversion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x y a b : ℕ) :
    (∑ j ∈ rect m n, phase (test x y m n j - test a b m n j)) =
      if x ≡ a [MOD m] ∧ y ≡ b [MOD n] then (m:ℂ)*n else 0 := by
  rw [rect,sum_product]
  have e (i j : ℕ) :
      phase (test x y m n (i,j) - test a b m n (i,j)) =
      phase ((i:ℝ)*x/m - (i:ℝ)*a/m) * phase ((j:ℝ)*y/n - (j:ℝ)*b/n) := by
    rw [← phase_add]
    unfold test
    congr 1
    ring
  simp_rw [e,← mul_sum]
  rw [← sum_mul,inversion hm,inversion hn]
  split_ifs <;> simp_all

namespace Sample

variable {I : Type*} (P : Sample I)

def coefficient (f : I → ℝ) := ∑ i ∈ P.labels, (P.w i:ℂ) * phase (f i)

lemma coefficient_zero : P.coefficient (fun _ => 0) = 1 := by
  simp only [coefficient,phase_zero,mul_one,← Complex.ofReal_sum,P.mass,Complex.ofReal_one]

lemma coefficient_shift (f : I → ℝ) (c : ℝ) :
    P.coefficient (fun i => f i-c) = P.coefficient f * conj (phase c) := by
  simp only [coefficient,phase_sub,sum_mul,mul_assoc]

lemma coefficient_norm (f : I → ℝ) (c : ℝ) :
    ‖P.coefficient (fun i => f i-c)‖ = ‖P.coefficient f‖ := by
  rw [coefficient_shift,norm_mul,Complex.norm_conj,phase_norm,mul_one]

end Sample

end

end Collatz.Fourier
