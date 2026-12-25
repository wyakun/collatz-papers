module

public import Collatz.Fourier.Scale
public import Mathlib.Data.Nat.ModEq

/-!
# Discrete inversion at arbitrary integer arguments
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

lemma reduce_phase {m : ℕ} (hm : 0 < m) (x j : ℕ) :
    phase ((j:ℝ)*x/m) = phase ((j:ℝ)*(x%m:ℕ)/m) := by
  have h : ((x%m:ℕ):ℝ) + m*(x/m:ℕ) = x := by exact_mod_cast Nat.mod_add_div x m
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  rw [← phase_shift ((j:ℝ)*(x%m:ℕ)/m) ((j:ℤ)*(x/m:ℕ))]
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  congr 1
  field_simp
  rw [h]

lemma inversion {m : ℕ} (hm : 0 < m) (x a : ℕ) :
    (∑ j ∈ range m, phase ((j:ℝ)*x/m - (j:ℝ)*a/m)) =
      if x ≡ a [MOD m] then (m:ℂ) else 0 := by
  simp only [phase_sub,reduce_phase hm x,reduce_phase hm a]
  have e (j : ℕ) :
      phase ((j:ℝ)*(x%m:ℕ)/m) * conj (phase ((j:ℝ)*(a%m:ℕ)/m)) =
      phase (j*((((x%m:ℕ):ℝ)-(a%m:ℕ))/m)) := by
    rw [← phase_sub]
    congr 1
    ring
  simp_rw [e]
  rw [ortho (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)]
  rfl

def rect (m n : ℕ) := range m ×ˢ range n

def test (x y m n : ℕ) (j : ℕ × ℕ) := (j.1:ℝ)*x/m + (j.2:ℝ)*y/n

lemma zero_in {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : (0,0) ∈ rect m n :=
  mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hn⟩

@[simp] lemma test_zero (x y m n : ℕ) : test x y m n (0,0) = 0 := by simp [test]

end

end Collatz.Fourier
