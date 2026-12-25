module

public import Collatz.BinaryExit.Period

/-!
# Digit tests with binomial exponents
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

open Digits

lemma low_power {z : ℕ} (hz : ¬4 ∣ z) :
    ∃ e u : ℕ, e ≤ 1 ∧ Odd u ∧ z = 2^e*u := by
  by_cases h : Odd z
  · exact ⟨0,z,by decide,h,by simp⟩
  refine ⟨1,z/2,le_rfl,?_,?_⟩
  · rw [Nat.odd_iff] at h ⊢
    omega
  · rw [Nat.odd_iff] at h
    norm_num
    omega

def few (z : ℕ) (b : ℕ → ℕ) (K v : ℕ) : ℝ :=
  if 4*hits δ z b (K+1) v < K then 1 else 0

lemma few_nn (z : ℕ) (b : ℕ → ℕ) (K v : ℕ) : 0 ≤ few z b K v := by
  rw [few]; split <;> norm_num

theorem fresh {p : ℝ} (hp : Bias p) {z : ℕ} (hz : ¬4 ∣ z)
    (b : ℕ → ℕ) (n K : ℕ) :
    E p (fun x : Bits n => few z b K (count x)) ≤
      4/3 * (9/10:ℝ)^K + (4:ℝ)^(K+1) / sd p n := by
  obtain ⟨e,u,he,hu,rfl⟩ := low_power hz
  let T := 4^(K+1)
  have hi : ∀ j, hits δ (2^e*u) b (K+1) (j+T) = hits δ (2^e*u) b (K+1) j :=
    hits_period _ _ _ le_rfl
  have hh := period_exceptions b (show δ < 1/8 by norm_num [δ]) he hu K T
    (by intro j; simp only [Digits.weight,hi])
  have hh' : ∑ j ∈ range T, few (2^e*u) b K j ≤ (T:ℝ) * (4/3 * (9/10:ℝ)^K) := by
    rw [exceptional] at hh
    simp only [few,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    linarith only [hh]
  have hn : ∀ j, |few (2^e*u) b K j| ≤ 1 := by
    intro j; rw [few]; split <;> norm_num
  have ht : ∀ j, few (2^e*u) b K (j+T) = few (2^e*u) b K j := by
    simp only [few,hi,implies_true]
  simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using
    periodic_test hp hn (by unfold T; positivity) ht hh' n

end

end Collatz.BinaryExit
