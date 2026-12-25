module

public import Collatz.Digits.Price

/-!
# Periodic and interval bounds for simultaneous queries
-/

@[expose] public section

namespace Collatz.Digits

open Finset

noncomputable section

namespace Bases

variable {δ q : ℝ} {a A : ℕ → ℕ} {b c v D n : ℕ} (h : Bases b c v)
include h

theorem price_bound (hd : δ < 1/12) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : ∀ i < n, ∀ l < i, a l < a i) (hA : ∀ i < n, ¬ c ∣ A i)
    (hv : ∀ i < n, v < a i) (hD : ∀ i < n, a i ≤ D) :
    ∑ j ∈ range (2*c^D), price b c δ q a A n j ≤
      ((2*c^D:ℕ):ℝ) * ((1+q)/2)^n := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    have hp := sum_le_sum (s := range (2*c^D))
      (fun j _ => h.price_pair hd hq hq' (ha n (by omega)) hA (hv n (by omega)) j)
    rw [sum_add_distrib,translate_right (h.price_periodic hD),← mul_sum] at hp
    have hh := ih (fun i hi => ha i (by omega)) (fun i hi => hA i (by omega))
      (fun i hi => hv i (by omega)) (fun i hi => hD i (by omega))
    rw [pow_succ]
    linarith only [hp,mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+q by positivity)]

theorem interval_bound (hd : δ < 1/12) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : ∀ i < n, ∀ l < i, a l < a i) (hA : ∀ i < n, ¬ c ∣ A i)
    (hv : ∀ i < n, v < a i) (hD : ∀ i < n, a i ≤ D)
    (s : ℕ) {N : ℕ} (hN : 2*c^D ≤ N) :
    ∑ j ∈ range N, price b c δ q a A n (s+j) ≤ 2*N*((1+q)/2)^n := by
  have hc := h.nonzero
  refine long_interval (by positivity) hN (by positivity)
    (fun j => price_nonneg hq (s+j)) (fun j => ?_) ?_
  · rw [← Nat.add_assoc,h.price_periodic hD]
  rw [translate_sum (h.price_periodic hD)]
  exact h.price_bound hd hq hq' ha hA hv hD

end Bases

end

end Collatz.Digits
