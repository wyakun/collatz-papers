module

public import Collatz.Powers.Prefix
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform suffixes on finite progressions

All sums count parameters with multiplicity. The test function on the
suffix can be arbitrary and natural-valued. When the suffix is empty
the whole parameter block has one image.
-/

@[expose] public section

namespace Collatz.Powers

open Finset

variable {d t n r a b : ℕ}

/-- Split offsets into even and odd offsets, regardless of their values. -/
lemma split_range (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ,sum_range_succ]
    omega

/-- A bijection at the minimal precision repeats on all longer dyadic blocks. -/
theorem uniform_range (f : ℕ → Bits n) (g : Bits n → ℕ)
    (h : ∀ i j, f i = f j ↔ i ≡ j [MOD 2^n]) (hr : n ≤ r) :
    (∑ i ∈ range (2^r), g (f i)) = 2^(r-n) * ∑ w : Bits n, g w := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,← Fin.sum_univ_eq_sum_range (fun i => g (f i))]
    exact Fintype.sum_bijective _ (word_bijective f h) _ g (fun _ => rfl)
  | succ r hr ih =>
    have hp : ∀ i, f (2^r+i) = f i := fun i =>
      (h _ _).mpr (Nat.ModEq.of_dvd (pow_dvd_pow _ hr) Nat.add_modEq_left)
    rw [Nat.pow_succ,Nat.mul_two,sum_range_add,show r+1-n = r-n+1 by omega]
    simp_rw [hp,ih,Nat.pow_succ]
    ring

lemma uniform_empty (f : ℕ → Bits n) (g : Bits n → ℕ) (hn : n = 0) (r : ℕ) :
    (∑ i ∈ range (2^r), g (f i)) = 2^(r-n) * ∑ w : Bits n, g w := by
  subst n
  apply uniform_range f g _ (Nat.zero_le _)
  intro i j
  simp [Bits,funext_iff,Nat.ModEq,Nat.mod_one]

theorem class_uniform (hd : 0 < d) (ha : a%2 = 1) (hb : b%2 = 1)
    (g : Bits n → ℕ) (hr : n ≤ r) :
    (∑ i ∈ range (2^r), g (bits (afterZeros d (a*(b+2^(branch d)*i))) n)) =
        2^(r-n) * ∑ w : Bits n, g w := by
  apply uniform_range _ _ _ hr
  intro i j
  rw [bits_iff,progression_precision hd ha hb]

/-- As the odd input runs over a block of 2^r consecutive odd numbers,
every n-bit suffix has exactly the same multiplicity. -/
theorem odd_uniform (hd : 0 < d) (ha : a%2 = 1) (hb : b%2 = 1)
    (g : Bits n → ℕ) (hr : n = 0 ∨ n + branch d ≤ r+1) :
    (∑ i ∈ range (2^r), g (bits (afterZeros d (a*(b+2*i))) n)) =
        2^(r-n) * ∑ w : Bits n, g w := by
  rcases hr with hn|hr
  · exact uniform_empty _ g hn _
  rcases branch_cases d with he|he
  · simpa only [he,Nat.pow_one] using class_uniform hd ha hb g (by omega : n ≤ r)
  obtain _|r := r
  · omega
  rw [Nat.pow_succ',split_range]
  have h₁ := class_uniform hd ha hb g (by omega : n ≤ r)
  have h₂ := class_uniform hd ha (by omega : (b+2)%2 = 1) g (by omega : n ≤ r)
  have h₃ : ∀ i : ℕ, b+2*(2*i) = b+2^(branch d)*i := fun i => by rw [he];ring
  have h₄ : ∀ i : ℕ, b+2*(2*i+1) = b+2+2^(branch d)*i := fun i => by rw [he];ring
  simp_rw [h₃,h₄,h₁,h₂]
  rw [show r+1-n = r-n+1 by omega,Nat.pow_succ]
  ring

end Collatz.Powers
