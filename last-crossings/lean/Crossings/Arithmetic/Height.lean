module
public import Crossings.Normalization
import Mathlib.NumberTheory.Height.NumberField

/-! Agreement with Mathlib's rational height. Natural logarithms. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Arithmetic
open Real

private theorem ratHeight_eq (x : ℚ) : ratHeight x = Height.logHeight₁ x :=
  (Rat.logHeight₁_eq_log_max x).symm

theorem ht_nonneg (x : ℚ) : 0 ≤ ratHeight x := by
  rw [ratHeight_eq]
  exact Height.zero_le_logHeight₁ x

@[simp] theorem ht_zero : ratHeight 0 = 0 := by
  simp only [ratHeight_eq, Height.logHeight₁_zero]

@[simp] theorem ht_one : ratHeight 1 = 0 := by
  simp only [ratHeight_eq, Height.logHeight₁_one]

@[simp] theorem ht_neg (x : ℚ) : ratHeight (-x) = ratHeight x := by
  simp only [ratHeight_eq, Height.logHeight₁_neg]

@[simp] theorem ht_inv (x : ℚ) : ratHeight x⁻¹ = ratHeight x := by
  simp only [ratHeight_eq, Height.logHeight₁_inv]

theorem ht_pow (x : ℚ) (n : ℕ) : ratHeight (x^n) = n * ratHeight x := by
  simp only [ratHeight_eq, Height.logHeight₁_pow]

theorem ht_zpow (x : ℚ) (n : ℤ) : ratHeight (x^n) = n.natAbs * ratHeight x := by
  simp only [ratHeight_eq, Height.logHeight₁_zpow]

theorem ht_mul (x y : ℚ) : ratHeight (x*y) ≤ ratHeight x + ratHeight y := by
  simp only [ratHeight_eq]
  exact Height.logHeight₁_mul_le _ _

theorem ht_div (x y : ℚ) : ratHeight (x/y) ≤ ratHeight x + ratHeight y := by
  simpa only [div_eq_mul_inv, ht_inv] using ht_mul x y⁻¹

theorem ht_add (x y : ℚ) : ratHeight (x+y) ≤ log 2 + ratHeight x + ratHeight y := by
  simpa [ratHeight_eq, NumberField.totalWeight_eq_finrank] using Height.logHeight₁_add_le x y

theorem ht_sub (x y : ℚ) : ratHeight (x-y) ≤ log 2 + ratHeight x + ratHeight y := by
  simpa only [sub_eq_add_neg, ht_neg] using ht_add x (-y)

theorem ht_sum {ι : Type*} (s : Finset ι) (x : ι → ℚ) :
    ratHeight (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, ratHeight (x i) := by
  simpa [ratHeight_eq, NumberField.totalWeight_eq_finrank] using Height.logHeight₁_sum_le s x

theorem ht_prod {ι : Type*} (s : Finset ι) (x : ι → ℚ) :
    ratHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ratHeight (x i) := by
  simp only [ratHeight_eq]
  exact Height.logHeight₁_prod_le _ _

theorem ht_nat (n : ℕ) : ratHeight n = log (n:ℝ) := by
  by_cases h : n = 0
  · simp [h]
  have : NeZero n := ⟨h⟩
  rw [ratHeight_eq, Rat.logHeight₁_natCast]

theorem ht_int (n : ℤ) : ratHeight n = log |(n:ℝ)| := by
  cases n with
  | ofNat n => simp [ht_nat, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc,ht_neg,abs_neg,abs_of_nonneg (by positivity)]
    simpa using ht_nat (n+1)

end Arithmetic
end Crossings
