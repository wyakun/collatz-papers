module

public import Collatz.Rates.SquareLayers
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The last valuation shells

The finite word law may collapse all shells with an all-odd
word. A joint distribution in the valuation retains even the
singleton at the left endpoint of the block.
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates

def order (m : ℕ) := m.factorization 2

def layer (t k : ℕ) (g : ℕ → ℕ) :=
  ∑ m ∈ block t, if order m = k then g m else 0

variable {t k : ℕ}

lemma pure_order (t : ℕ) : order (2^t) = t := Nat.factorization_pow_self Nat.prime_two

lemma odd_order {u : ℕ} (hu : u%2 = 1) (k : ℕ) : order (2^k*u) = k := by
  rw [order,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd
      (show ¬ 2 ∣ u by omega),add_zero]

lemma shell_order (hk : k < t) (i : ℕ) :
    order (2^t + 2^k*(2*i+1)) = k := by
  rw [(shell_index hk i).1]
  exact odd_order (by have := (shell_index hk i).2; omega) _

lemma layer_formula (t k : ℕ) (g : ℕ → ℕ) :
    layer t k g = (if k < t then shell g t k else 0) +
      (if t=k then g (2^t) else 0) := by
  rw [layer,split_block _ (le_refl t)]
  congr 1
  · have hh (j : ℕ) (hj : j ∈ range t) :
        shell (fun m => if order m=k then g m else 0) t j =
          if j=k then shell g t j else 0 := by
      simp only [shell,shell_order (mem_range.mp hj)]
      split <;> simp_all
    rw [sum_congr rfl hh,sum_ite_eq']
    simp
  · simp [rest,pure_order]

lemma layer_exact (hk : k < t) (g : ℕ → ℕ) : layer t k g = shell g t k := by
  simp [layer_formula,hk,hk.ne']

lemma layer_size (hk : k ≤ t) (g : ℕ → ℕ) (hg : ∀ i, g i ≤ 1) :
    layer t k g ≤ 2^(t-k) := by
  rcases hk.eq_or_lt with rfl|h
  · simpa [layer_formula] using hg (2^k)
  rw [layer_exact h,shell]
  calc
    _ ≤ ∑ _i ∈ range (2^(t-k-1)), (1:ℕ) := sum_le_sum fun _ _ => hg _
    _ = 2^(t-k-1) := by simp
    _ ≤ 2^(t-k) := Nat.pow_le_pow_right (by decide) (by omega)

lemma layer_total (t : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ range (t+1), layer t k g = ∑ m ∈ block t, g m := by
  rw [sum_range_succ,split_block _ (le_refl t)]
  have hv : layer t t g = g (2^t) := by simp [layer_formula]
  rw [hv]
  simp only [rest,Nat.sub_self,pow_zero,sum_range_one,mul_zero,add_zero]
  exact congrArg (· + g (2^t)) (sum_congr rfl fun _ hk => layer_exact (mem_range.mp hk) _)

end Collatz.SquareProfile
