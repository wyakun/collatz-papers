module

public import Collatz.Basic.Affine
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Local alignment after deleting the common-depth prefix

The two inputs here start the competing tails, not the full words.
Only d and e steps are taken before comparing their remaining clocks.
There is no dependence on the length of the deleted prefix.
-/

@[expose] public section

namespace Collatz.B2

open Function

def initialDifference (x z d e : ℕ) : ℤ :=
  2^d * (z:ℤ) - 2^e * (x:ℤ)

def alignedDifference (x z d e : ℕ) : ℤ :=
  3^(oddCount x d) * (T^[e] z:ℤ) - 3^(oddCount z e) * (T^[d] x:ℤ)

theorem alignment (x z d e : ℕ) :
    (2:ℤ)^(d+e) * alignedDifference x z d e =
      3^(oddCount x d + oddCount z e) * initialDifference x z d e +
      3^(oddCount x d) * 2^d * (offset z e:ℤ) -
      3^(oddCount z e) * 2^e * (offset x d:ℤ) := by
  have hx : (2:ℤ)^d * (T^[d] x:ℤ) = 3^(oddCount x d) * (x:ℤ) + (offset x d:ℤ) := by
    exact_mod_cast affine x d
  have hz : (2:ℤ)^e * (T^[e] z:ℤ) = 3^(oddCount z e) * (z:ℤ) + (offset z e:ℤ) := by
    exact_mod_cast affine z e
  unfold alignedDifference initialDifference
  rw [pow_add, pow_add]
  linear_combination (3:ℤ)^(oddCount x d) * 2^d * hz -
    (3:ℤ)^(oddCount z e) * 2^e * hx

lemma smallTerm (x z d e : ℕ) :
    (3:ℤ)^(oddCount x d) * 2^d * (offset z e:ℤ) ≤ 2^(d+e) * 3^(d+e) := by
  have ho : (offset z e:ℤ) ≤ 3^e := by
    exact_mod_cast (Nat.le_add_right _ _).trans (offset_bound z e)
  have h₁ : (3:ℤ)^(oddCount x d) ≤ 3^d :=
    pow_le_pow_right₀ (by norm_num) (oddCount_le x d)
  have h₂ : (2:ℤ)^d ≤ 2^(d+e) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right d e)
  calc
    _ ≤ (3:ℤ)^d * 2^(d+e) * 3^e := by gcongr
    _ = _ := by rw [pow_add 3]; ring

/-- A polynomial bound for the initial difference and logarithmic d+e
give a polynomial bound for the integer defining the aligned state. -/
theorem alignment_bound (x z d e : ℕ) :
    |alignedDifference x z d e| ≤ (3:ℤ)^(d+e) * (|initialDifference x z d e| + 2) := by
  let A := (2:ℤ)^(d+e)
  let M := (3:ℤ)^(d+e)
  have hA : 1 ≤ A := one_le_pow₀ (by decide)
  have hc : (3:ℤ)^(oddCount x d + oddCount z e) ≤ A * M :=
    (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 3)
      (Nat.add_le_add (oddCount_le x d) (oddCount_le z e))).trans
      (le_mul_of_one_le_left (by positivity) hA)
  have hx := smallTerm x z d e
  have hz := smallTerm z x e d
  rw [Nat.add_comm e d] at hz
  have h₁ : 0 ≤ (3:ℤ)^(oddCount x d) * 2^d * (offset z e:ℤ) := by positivity
  have h₂ : 0 ≤ (3:ℤ)^(oddCount z e) * 2^e * (offset x d:ℤ) := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hc (abs_nonneg (initialDifference x z d e))
  rw [← abs_of_nonneg (by positivity : (0:ℤ) ≤ 3^(oddCount x d + oddCount z e)),
    ← abs_mul] at h₃
  have hh := abs_le.mp h₃
  apply le_of_mul_le_mul_left _ (show 0 < A from lt_of_lt_of_le zero_lt_one hA)
  rw [← abs_of_pos (show 0 < A from lt_of_lt_of_le zero_lt_one hA),
    ← abs_mul, abs_of_pos (show 0 < A from lt_of_lt_of_le zero_lt_one hA)]
  unfold A M at *
  rw [alignment, abs_le]
  constructor <;> linarith only [hh.1,hh.2,hx,hz,h₁,h₂]

/-- The integer offset decides whether the next parities differ. -/
theorem mismatch (u v i j : ℕ) :
    ((3:ℤ)^i * v - 3^j * u) % 2 = 1 ↔ u % 2 ≠ v % 2 := by
  have hp (k : ℕ) : (3:ℤ)^k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide
  rw [Int.sub_emod, Int.mul_emod, Int.mul_emod ((3:ℤ)^j), hp, hp]
  omega

end Collatz.B2
