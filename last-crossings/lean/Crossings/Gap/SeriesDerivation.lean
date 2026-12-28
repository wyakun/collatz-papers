module
public import Crossings.Gap.Ramification
public import Mathlib.RingTheory.Derivation.Basic

/-! Euler operators on ramified Laurent series, with or without a
derivation on the coefficient field. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap.Series
open Function HahnSeries
-- Prefer coefficientwise scalar multiplication over the power series tower.
attribute [local instance high] HahnSeries.instAlgebra
variable {k K : Type} [Field k] [Field K] [Algebra K k]

variable (δ : Derivation K k k) (d : k)

def twistLinear : LaurentSeries k →ₗ[K] LaurentSeries k where
  toFun x := {
    coeff n := δ (x.coeff n) + (n:k) * d * x.coeff n
    isPWO_support' := by
      refine x.isPWO_support.mono ?_
      intro i hi
      rw [HahnSeries.mem_support]
      exact fun h => hi (by simp [h]) }
  map_add' x y := by
    ext i
    simp only [coeff_add, map_add, mul_add]
    abel
  map_smul' c x := by
    ext i
    simp [coeff_smul, smul_add, Algebra.mul_smul_comm]

theorem supp_twist (x : LaurentSeries k) :
    (twistLinear δ d x).support ⊆ x.support := by
  intro i hi
  rw [HahnSeries.mem_support]
  exact fun h => hi (show δ (x.coeff i) + (i:k) * d * x.coeff i = 0 by simp [h])

theorem twist_coeff (x : LaurentSeries k) (i : ℤ) :
    (twistLinear δ d x).coeff i = δ (x.coeff i) + (i:k) * d * x.coeff i := rfl

def twist : Derivation K (LaurentSeries k) (LaurentSeries k) where
  toLinearMap := twistLinear δ d
  map_one_eq_zero' := by
    ext i
    by_cases h : i = 0 <;> simp [twist_coeff,coeff_one,h]
  leibniz' x y := by
    ext i
    rw [twist_coeff, smul_eq_mul, smul_eq_mul, mul_comm y, coeff_add, coeff_mul,
      coeff_mul_right' y.isPWO_support (supp_twist δ d y),
      coeff_mul_left' x.isPWO_support (supp_twist δ d x),
      map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← (Finset.mem_antidiagonal.mp hj).2.2, Int.cast_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, twist_coeff, twist_coeff]
    ring

theorem coeff_twist (x : LaurentSeries k) (i : ℤ) :
    (twist δ d x).coeff i = δ (x.coeff i) + (i:k) * d * x.coeff i := rfl

theorem twist_single (i : ℤ) (a : k) :
    twist δ d (single i a) = single i (δ a + (i:k) * d * a) := by
  ext j
  by_cases h : j = i <;> simp [coeff_twist, h]

theorem coeff_mul_witness {x y : LaurentSeries k} {n : ℤ} (h : (x*y).coeff n ≠ 0) :
    ∃ i j : ℤ, x.coeff i ≠ 0 ∧ y.coeff j ≠ 0 ∧ i+j = n := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩, h, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,Finset.mem_antidiagonal.mp h⟩

def coeffMap (n : ℤ) : LaurentSeries k →ₗ[K] k where
  toFun x := x.coeff n
  map_add' _ _ := coeff_add
  map_smul' _ _ := coeff_smul

theorem coeffMap_apply (n : ℤ) (x : LaurentSeries k) :
    coeffMap (K := K) n x = x.coeff n := rfl

end Crossings.Gap.Series

