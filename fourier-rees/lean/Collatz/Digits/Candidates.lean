module

public import Collatz.Digits.Cost

/-!
# Weighted candidates for the loss of divisibility
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

open Classical

def passes (b c : ℕ) (δ : ℝ) (a A : ℕ → ℕ) (n j : ℕ) :=
  ∑ i ∈ range n, if success δ (value b c (A i) (a i) j) then (1:ℕ) else 0

lemma price_exp (b c : ℕ) (δ β : ℝ) (a A : ℕ → ℕ) (n j : ℕ) :
    Real.exp (-β*passes b c δ a A n j) = price b c δ (Real.exp (-β)) a A n j := by
  unfold passes price
  rw [Nat.cast_sum,mul_sum,Real.exp_sum]
  refine prod_congr rfl (fun i _ => ?_)
  unfold discount
  split <;> simp

variable {δ β C : ℝ} {a A : ℕ → ℕ} {b c v D n s N : ℕ}

/-- There is no lower bound on individual masses. In particular the
estimate applies after retaining an arbitrary subset of the exponents. -/
theorem Bases.candidates (h : Bases b c v) (hd : δ < 1/12) (hβ : 0 ≤ β)
    (ha : ∀ i < n, ∀ l < i, a l < a i) (hA : ∀ i < n, ¬ c ∣ A i)
    (hv : ∀ i < n, v < a i) (hD : ∀ i < n, a i ≤ D)
    (hN : 2*c^D ≤ N) (S : Finset ℕ) (hS : S ⊆ Ico s (s+N))
    (w : ℕ → ℝ) (hc : 0 ≤ C) (hw : ∀ j ∈ S, w j ≤ C) :
    ∑ j ∈ S, w j * Real.exp (-β*passes b c δ a A n j) ≤
      C * (2*N*((1+Real.exp (-β))/2)^n) := by
  have hq := (Real.exp_pos (-β)).le
  have hq' : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  simp only [price_exp]
  refine (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hw j hj)
    (price_nonneg hq j))).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hS
    (fun j _ _ => price_nonneg hq j)).trans ?_) hc
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  exact h.interval_bound hd hq hq' ha hA hv hD s hN

end

end Collatz.Digits
