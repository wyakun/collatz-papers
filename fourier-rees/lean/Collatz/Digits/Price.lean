module

public import Collatz.Digits.Discount

/-!
# Arbitrary unit multipliers at increasing precisions
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

/-- A list of tests has arbitrary unit factors A and increasing
precisions a. It only includes the queries above the fixed digits. -/
def price (b c : ℕ) (δ q : ℝ) (a A : ℕ → ℕ) (n j : ℕ) :=
  ∏ i ∈ range n, discount δ q (value b c (A i) (a i) j)

variable {δ q : ℝ} {a A : ℕ → ℕ} {b c v D n : ℕ}

lemma price_nonneg (hq : 0 ≤ q) (j : ℕ) : 0 ≤ price b c δ q a A n j :=
  prod_nonneg fun _ _ => discount_nonneg hq _ _

namespace Bases

variable (h : Bases b c v)
include h

lemma price_periodic (ha : ∀ i < n, a i ≤ D) (j : ℕ) :
    price b c δ q a A n (j+2*c^D) = price b c δ q a A n j := by
  refine prod_congr rfl (fun i hi => ?_)
  obtain ⟨z,hz⟩ := h.periodic (A := A i) (ha i (mem_range.mp hi)) j
  rw [hz,same_discount]

lemma previous (ha : ∀ i < n, a i < a n) (hA : ∀ i < n, ¬ c ∣ A i)
    (hv : v < a n) (j : ℕ) :
    price b c δ q a A n (j+2*c^(a n-1-v)) = price b c δ q a A n j := by
  refine prod_congr rfl (fun i hi => ?_)
  obtain ⟨z,hz⟩ := h.lower (hA i (mem_range.mp hi)) hv (ha i (mem_range.mp hi)) j
  rw [hz,same_discount]

lemma price_pair (hd : δ < 1/12) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : ∀ i < n, a i < a n) (hA : ∀ i < n+1, ¬ c ∣ A i)
    (hv : v < a n) (j : ℕ) :
    price b c δ q a A (n+1) j + price b c δ q a A (n+1) (j+2*c^(a n-1-v)) ≤
      (1+q)*price b c δ q a A n j := by
  have he := h.previous (δ := δ) (q := q) ha (A := A) (fun i hi => hA i (by omega)) hv j
  obtain ⟨z,hz,he'⟩ := h.current (hA n (by omega)) hv j
  unfold price at *
  rw [prod_range_succ,prod_range_succ,he,he',← mul_add,
    mul_comm (1+q)]
  exact mul_le_mul_of_nonneg_left (discount_pair hd h.nonzero h.small hz hq') (price_nonneg hq _)

end Bases

end

end Collatz.Digits
