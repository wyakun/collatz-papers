module

public import Collatz.Conditioning.Mode

/-!
# Uniform control of the conditioning ratio
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p : ℝ} {n m u : ℕ} {C : ℝ}

lemma previous (hC : 0 ≤ C)
    (h : ∀ k, ((u:ℝ)+1+1)*atom p (u+1) k ≤ C) (k : ℕ) :
    ((u:ℝ)+1)*atom p u k ≤ C := by
  by_cases hk : u < k
  · rw [Bridge.atom_choose,Nat.choose_eq_zero_of_lt hk,Nat.cast_zero,zero_mul,zero_mul,mul_zero]
    exact hC
  have hk' : (k:ℝ) ≤ u := by exact_mod_cast le_of_not_gt hk
  have h₁ := mul_le_mul_of_nonneg_left (h k) (by linarith : 0 ≤ (u:ℝ)+1-k)
  have h₂ := mul_le_mul_of_nonneg_left (h (k+1)) (by positivity : 0 ≤ (k:ℝ)+1)
  rw [advance p (le_of_not_gt hk)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (u:ℝ)+1+1)
  linarith only [h₁,h₂]

lemma shorten (hu : u ≤ n) (hC : 0 ≤ C)
    (h : ∀ k, ((n:ℝ)+1)*atom p n k ≤ C) (k : ℕ) :
    ((u:ℝ)+1)*atom p u k ≤ C := by
  induction n,hu using Nat.le_induction with
  | base => exact h k
  | succ n _ ih =>
    apply ih
    apply previous hC
    simpa only [Nat.cast_add,Nat.cast_one] using h

theorem atom_comparison (hp : Bias p) (hm : (n:ℝ)*p=m) (hm' : m ≤ n) (hu : u ≤ n) (k : ℕ) :
    atom p u k ≤ (((n:ℝ)+1)/(u+1))*atom p n m := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (atom _ _ _)]
  exact shorten hu (mul_nonneg (by positivity) (atom_nonneg hp _ _))
    (fun l => mul_le_mul_of_nonneg_left (at_mean hp hm hm' l) (by positivity)) k

lemma ratio_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hu : η*n ≤ u) : ((n:ℝ)+1)/(u+1) ≤ 1/η := by
  rw [div_le_div_iff₀ (by positivity) hη]
  linarith

end

end Collatz.Conditioning
