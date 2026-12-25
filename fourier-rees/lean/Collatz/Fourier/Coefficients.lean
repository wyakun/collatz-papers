module

public import Collatz.Fourier.Product

/-!
# Relative error from the absolute sum of raw characters
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

namespace Sample

variable {I : Type*} (P : Sample I) (x y : I → ℕ) {m n : ℕ}

def atPair (a b m n : ℕ) (i : I) := x i ≡ a [MOD m] ∧ y i ≡ b [MOD n]

def sumError (P : Sample I) (x y : I → ℕ) (m n : ℕ) :=
  ∑ j ∈ (rect m n).erase (0,0), ‖P.coefficient (fun i => test (x i) (y i) m n j)‖

lemma mass_identity (hm : 0 < m) (hn : 0 < n) (a b : ℕ) :
    (∑ j ∈ rect m n, P.coefficient
      (fun i => test (x i) (y i) m n j - test a b m n j)) =
      (P.prob (atPair x y a b m n):ℂ) * ((m:ℂ)*n) := by
  classical
  unfold coefficient
  rw [sum_comm,prob,mean,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,pair_inversion hm hn]
  by_cases h : x i ≡ a [MOD m] ∧ y i ≡ b [MOD n]
  · simp [h,atPair]
  simp [h,atPair]

theorem product_error (hm : 0 < m) (hn : 0 < n) (a b : ℕ) :
    |P.prob (atPair x y a b m n) * ((m:ℝ)*n) - 1| ≤ P.sumError x y m n := by
  let f := fun j => P.coefficient (fun i =>
    test (x i) (y i) m n j - test a b m n j)
  have hh := sum_erase_eq_sub (f := f) (zero_in hm hn)
  have hv : f (0,0) = 1 := by simp [f,coefficient_zero]
  rw [hv] at hh
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ← mass_identity _ _ _ hm hn]
  change ‖(∑ j ∈ rect m n, f j) - 1‖ ≤ _
  rw [← hh]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun j _ => P.coefficient_norm _ _

end Sample

end

end Collatz.Fourier
