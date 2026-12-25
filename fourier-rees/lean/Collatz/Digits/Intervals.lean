module

public import Collatz.Digits.Iterate

/-!
# Uniform bounds over long intervals of exponents
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {δ : ℝ} {e u : ℕ} (b : ℕ → ℕ)

lemma long_interval {f : ℕ → ℝ} {T N : ℕ} {C : ℝ}
    (hT : 0 < T) (hN : T ≤ N) (hC : 0 ≤ C) (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j, f (j+T) = f j) (he : ∑ j ∈ range T, f j ≤ T*C) :
    ∑ j ∈ range N, f j ≤ 2*N*C := by
  let n := N/T + 1
  have h₁ : N ≤ T*n := by
    rw [show T*n = T*(N/T)+T by unfold n; rw [Nat.mul_succ]]
    have heq := Nat.mod_add_div N T
    have := Nat.mod_lt N hT
    omega
  have h₂ : n*T ≤ 2*N := by
    unfold n
    rw [Nat.succ_mul,Nat.mul_comm _ T]
    have := Nat.mul_div_le N T
    omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h₁) (fun i _ _ => hf i)).trans ?_
  rw [multi_period h]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hC

lemma full_period (k : ℕ) (u : ℕ) (δ : ℝ) (j : ℕ) :
    weight δ u b (k+1) (j+4^(k+1)) = weight δ u b (k+1) j := by
  rw [weight,hits_period _ _ _ le_rfl,← weight]

lemma simple_power (k : ℕ) :
    (3/4:ℝ)^(k+1-2) ≤ 4/3 * (3/4:ℝ)^k := by
  rcases k with _|k
  · norm_num
  · rw [show k+1+1-2=k by omega,pow_succ]
    exact le_of_eq (by ring)

theorem interval_cost (hd : δ < 1/8) (he : e ≤ 1) (hu : Odd u)
    {k N : ℕ} (hN : 4^(k+1) ≤ N) :
    ∑ j ∈ range N, weight δ (2^e*u) b (k+1) j ≤
      8/3 * N * (3/4:ℝ)^k := by
  refine (long_interval (by positivity) hN (by positivity) (weight_nonneg _ _ _ _)
      (full_period b _ _ _) (period_cost b hd he hu _ _ le_rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left (simple_power k)
    (by positivity : (0:ℝ) ≤ 2*N)).trans_eq ?_
  ring

end

end Collatz.Digits
