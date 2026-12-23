module

public import Collatz.Reversal.Endpoint
public import Collatz.Fluctuations.Window

/-!
# Valuation and excess under the uniform integer input
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers Rates SquareProfile SquareProfile.Condition Fluctuations Real

noncomputable section

/-- Actual cell probability before the exponential rescaling. -/
def raw (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  (layer t z.1 (fun m => test (event c) z.2 (wordAt d t m)) : ℝ) / 2^t

def kept (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  if z.1 < stop d t then raw d c t z else 0

variable {t k h d : ℕ}

lemma event_high (c : Condition) (ht : 0 < t) (w : Bits t) (h : event c w) : High w := by
  cases c with
  | high => exact h
  | safe => exact Safe.high h ht

lemma raw_nn (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) : 0 ≤ raw d c t z := by
  unfold raw
  positivity

lemma kept_bounds (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :
    0 ≤ kept d c t z ∧ kept d c t z ≤ raw d c t z := by
  unfold kept
  split <;> simp [raw_nn]

lemma raw_support (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ)
    (hz : z ∉ range (t+1) ×ˢ range (t+1)) : raw d c t z = 0 := by
  simp only [mem_product,mem_range] at hz
  by_cases hk : t < z.1
  · simp [raw,layer_formula,not_lt.mpr hk.le,hk.ne]
  have hv (w : Bits t) : test (event c) z.2 w = 0 := by
    have := count_le w
    simp [test,show count w ≠ bar t+z.2 by omega]
  simp [raw,layer,hv]

lemma raw_sum (d : ℕ) (c : Condition) (t : ℕ) : Summable (raw d c t) :=
  summable_of_ne_finset_zero (s := range (t+1) ×ˢ range (t+1)) (raw_support d c t)

lemma kept_sum (d : ℕ) (c : Condition) (t : ℕ) : Summable (kept d c t) :=
  Summable.of_nonneg_of_le (fun z => (kept_bounds _ _ _ z).1)
    (fun z => (kept_bounds _ _ _ z).2) (raw_sum _ _ _)

theorem raw_total (d : ℕ) (c : Condition) (ht : 0 < t) :
    total (raw d c t) = probability d t (event c) := by
  rw [total,tsum_eq_sum (raw_support d c t),sum_product,sum_comm]
  simp only [raw,← sum_div,← Nat.cast_sum,layer_total]
  rw [sum_comm]
  simp only [test_total (event_high c ht),probability,eventCount,card_filter]

lemma raw_part (hd : 0 < d) (c : Condition) (h : ℕ) (hk : k < cutoff d t) :
    raw d c t (k,h) = part d k t (fun w => event c w ∧ count w = bar t+h) := by
  rw [raw,layer_exact (hk.trans_le (cutoff_le hd t)),shell_sum hd _ (test (event c) h),
    part,← normalized_shell hd hk]
  simp only [contribution,test,shellCount,card_filter]
  exact hk.trans_le (cutoff_le hd _)

end

end Collatz.HigherProfile
