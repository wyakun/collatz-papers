module

public import Collatz.Digits.Intervals

/-!
# Explicit constants for bad binary queries
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {δ : ℝ} {e u : ℕ} (b : ℕ → ℕ)

/-- The cutoff is k/4 successes among queries 0 through k. -/
def exceptional (δ : ℝ) (u : ℕ) (b : ℕ → ℕ) (k N : ℕ) :=
  (range N).filter (fun j => 4*hits δ u b (k+1) j < k)

lemma markov_factor {h k : ℕ} (hh : 4*h < k) :
    (1:ℝ) ≤ (6/5:ℝ)^k * (1/2:ℝ)^h := by
  calc
    _ ≤ ((6/5:ℝ)^4*(1/2))^h := one_le_pow₀ (by norm_num)
    _ = (6/5:ℝ)^(4*h) * (1/2:ℝ)^h := by rw [pow_mul,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hh.le) (by positivity)

theorem exceptions {k N : ℕ} {C : ℝ}
    (h : ∑ j ∈ range N, weight δ u b (k+1) j ≤ C * (3/4:ℝ)^k) :
    ((exceptional δ u b k N).card:ℝ) ≤ C * (9/10:ℝ)^k := by
  calc
    _ = ∑ _j ∈ exceptional δ u b k N, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ exceptional δ u b k N, (6/5:ℝ)^k * weight δ u b (k+1) j :=
      sum_le_sum (fun _ hj => markov_factor (mem_filter.mp hj).2)
    _ ≤ ∑ j ∈ range N, (6/5:ℝ)^k * weight δ u b (k+1) j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _)
    _ ≤ (6/5:ℝ)^k * (C * (3/4:ℝ)^k) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_left_comm,← mul_pow]; norm_num

theorem interval_exceptions (hd : δ < 1/8) (he : e ≤ 1) (hu : Odd u)
    {k N : ℕ} (hN : 4^(k+1) ≤ N) :
    ((exceptional δ (2^e*u) b k N).card:ℝ) ≤ 8/3 * N * (9/10:ℝ)^k :=
  exceptions b (interval_cost b hd he hu hN)

theorem period_exceptions (hd : δ < 1/8) (he : e ≤ 1) (hu : Odd u)
    (k P : ℕ) (hP : ∀ j, weight δ (2^e*u) b (k+1) (j+P) =
      weight δ (2^e*u) b (k+1) j) :
    ((exceptional δ (2^e*u) b k P).card:ℝ) ≤ 4/3 * P * (9/10:ℝ)^k := by
  apply exceptions
  have h := any_period (by positivity) (full_period b k _ _) hP
    (period_cost b hd he hu _ _ le_rfl)
  refine h.trans ((mul_le_mul_of_nonneg_left (simple_power k) (Nat.cast_nonneg P)).trans_eq ?_)
  ring

end

end Collatz.Digits
