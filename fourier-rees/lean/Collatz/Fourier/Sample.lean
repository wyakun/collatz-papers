module

public import Collatz.Fourier.Grid
public import Mathlib.Data.Int.Interval

/-!
# A finite probability space and its absolute Fourier sum
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

structure Sample (I : Type*) where
  labels : Finset I
  w : I → ℝ
  nonneg : ∀ i ∈ labels, 0 ≤ w i
  mass : ∑ i ∈ labels, w i = 1

def band (F : ℕ) := (Ioo (-(F:ℤ)) (F:ℤ)).erase 0

namespace Sample

variable {I : Type*} (P : Sample I) (y : I → ℝ)

def mean (f : I → ℝ) := ∑ i ∈ P.labels, P.w i * f i

open Classical in
def prob (p : I → Prop) := P.mean (fun i => if p i then 1 else 0)

lemma mean_mono {f g : I → ℝ} (h : ∀ i ∈ P.labels, f i ≤ g i) :
    P.mean f ≤ P.mean g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (P.nonneg i hi)

lemma mean_const (t : ℝ) : P.mean (fun _ => t) = t := by
  rw [mean, ← sum_mul,P.mass,one_mul]

lemma mean_add (f g : I → ℝ) :
    P.mean (fun i => f i + g i) = P.mean f + P.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_div (f : I → ℝ) (d : ℝ) :
    P.mean (fun i => f i / d) = P.mean f / d := by
  simp only [mean,div_eq_mul_inv,sum_mul,mul_assoc]

lemma mean_sum {J : Type*} (s : Finset J) (f : I → J → ℝ) :
    P.mean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, P.mean (fun i => f i j) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

def transform (k : ℤ) := ∑ i ∈ P.labels, (P.w i : ℂ) * phase (k*y i)

def error (F : ℕ) := ∑ k ∈ band F, ‖P.transform y k‖

lemma error_nonneg (F : ℕ) : 0 ≤ P.error y F := sum_nonneg fun _ _ => norm_nonneg _

lemma transform_zero : P.transform y 0 = 1 := by
  simp only [transform,Int.cast_zero,zero_mul,phase_zero,mul_one,← Complex.ofReal_sum,
    P.mass,Complex.ofReal_one]

lemma transform_shift (c : ℝ) (k : ℤ) :
    P.transform (fun i => y i + c) k = P.transform y k * phase (k*c) := by
  simp only [transform,mul_add,phase_add,sum_mul,mul_assoc]

lemma error_shift (c : ℝ) (F : ℕ) :
    P.error (fun i => y i + c) F = P.error y F := by
  simp only [error,transform_shift,norm_mul,phase_norm,mul_one]

end Sample

end

end Collatz.Fourier
