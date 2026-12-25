module

public import Collatz.Digits.Cyclic

/-!
# Repeated tests on a complete period
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

variable {δ : ℝ} {e u : ℕ} (b : ℕ → ℕ)

theorem period_cost (hd : δ < 1/8) (he : e ≤ 1) (hu : Odd u)
    (k i : ℕ) (hi : i ≤ k+1) :
    ∑ j ∈ range (4^(k+1)), weight δ (2^e*u) b i j ≤
      ((4^(k+1):ℕ):ℝ) * (3/4:ℝ)^(i-2) := by
  induction i with
  | zero =>
    simp only [weight,hits,range_zero,sum_empty,pow_zero,sum_const,card_range,
      nsmul_eq_mul,Nat.zero_sub,mul_one,le_refl]
  | succ i ih =>
    by_cases h : 2 ≤ i
    · refine (one_step b hd he h hu (k := k) (by omega)).trans
        ((mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq ?_)
      rw [show i+1-2=i-2+1 by omega,pow_succ]
      ring
    refine (sum_le_sum (s := range (4^(k+1))) (fun j _ => weight_le δ (2^e*u) b (i+1) j)).trans ?_
    simp [show i+1-2=0 by omega]

lemma multi_period {f : ℕ → ℝ} {T : ℕ} (h : ∀ j, f (j+T) = f j) (n : ℕ) :
    ∑ j ∈ range (T*n), f j = n * ∑ j ∈ range T, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,translate_sum h,Nat.cast_succ,add_mul,one_mul]

lemma any_period {f : ℕ → ℝ} {P T : ℕ} {C : ℝ} (hT : 0 < T)
    (h : ∀ j, f (j+T) = f j) (h' : ∀ j, f (j+P) = f j)
    (he : ∑ j ∈ range T, f j ≤ T*C) :
    ∑ j ∈ range P, f j ≤ P*C := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hT)
  rw [← multi_period h',Nat.mul_comm,multi_period h,mul_left_comm (T:ℝ) (P:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end

end Collatz.Digits
