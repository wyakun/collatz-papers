module

public import Collatz.Powers.Counts
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Field

/-!
# Normalized shell weights and conditional survival

All probabilities are ordinary ratios of finite counts. The shell formula
handles zero free bits by a denominator of one.
-/

@[expose] public section

namespace Collatz.Powers

open Finset

open Classical

variable {d t k : ℕ}

noncomputable def probability (d t : ℕ) (P : Bits t → Prop) : ℝ :=
  (eventCount d t P:ℝ) / 2^t

noncomputable def conditionalShell (d k t : ℕ) (P : Bits t → Prop) : ℝ :=
  (shellCount d k t P:ℝ) / 2^free d k t

noncomputable def survival (d t : ℕ) : ℝ := (survivalCount d t:ℝ) / 2^t

noncomputable def endpoint (d t : ℕ) : ℝ := (endpointCount d t:ℝ) / 2^t

lemma normalized_shell (hd : 0 < d) (hk : k < cutoff d t) (P : Bits t → Prop) :
    ((2^(t-k-1-free d k t)*shellCount d k t P : ℕ):ℝ)/2^t =
      (1/2^(k+1))*conditionalShell d k t P := by
  have hf := free_le hd k t
  have hkt := hk.trans_le (cutoff_le hd t)
  have hp : (2:ℝ)^(t-k-1-free d k t)*2^(k+1)*2^free d k t = 2^t := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  unfold conditionalShell
  push_cast
  rw [← hp]
  field_simp

lemma normalized_tail (hd : 0 < d) (P : Bits t → Prop) :
    ((if P (allOdd t) then 2^(t-cutoff d t) else 0 : ℕ) : ℝ) / 2^t =
      if P (allOdd t) then 1 / 2^cutoff d t else 0 := by
  by_cases h : P (allOdd t)
  · simp only [ite_eq_left h,Nat.cast_pow,Nat.cast_ofNat]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel (cutoff_le hd t),one_mul]
  simp [h]

/-- Probability of every event in the full word, including its all-odd atom. -/
theorem probability_law (hd : 0 < d) (t : ℕ) (P : Bits t → Prop) :
    probability d t P =
      (∑ k ∈ range (cutoff d t), (1/2^(k+1))*conditionalShell d k t P) +
      (if P (allOdd t) then 1/2^cutoff d t else 0) := by
  unfold probability
  rw [event_law hd,Nat.cast_add,Nat.cast_sum,add_div,Finset.sum_div,normalized_tail hd]
  congr 1
  exact sum_congr rfl fun k hk => normalized_shell hd (mem_range.mp hk) P

theorem survival_law (hd : 2 ≤ d) (ht : 0 < t) :
    survival d t = (∑ k ∈ range (cutoff d t), (1/2^(k+1))*conditionalShell d k t Safe) +
      1/2^cutoff d t := by
  rw [survival,survival_event hd ht]
  change probability d t Safe = _
  rw [probability_law (by omega : 0 < d),ite_eq_left (allOdd_safe t)]

theorem endpoint_law (hd : 2 ≤ d) (ht : 0 < t) :
    endpoint d t = (∑ k ∈ range (cutoff d t), (1/2^(k+1))*conditionalShell d k t High) +
      1/2^cutoff d t := by
  rw [endpoint,endpoint_event hd ht]
  change probability d t High = _
  rw [probability_law (by omega : 0 < d),ite_eq_left ((allOdd_safe t).high ht)]

theorem probability_bounds (hd : 2 ≤ d) (ht : 0 < t) :
    0 < survival d t ∧ survival d t ≤ endpoint d t ∧ endpoint d t ≤ 1 := by
  have h := count_bounds hd ht
  have hp : 0 < survivalCount d t := lt_of_lt_of_le (by positivity) h.1
  have hu : endpointCount d t ≤ 2^t := by
    rw [← block_card]
    exact card_filter_le _ _
  unfold survival endpoint
  refine ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast h.2) (by positivity),?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hu

theorem conditional_ratio (hd : 2 ≤ d) (ht : 0 < t) :
    0 < endpointCount d t ∧
    survival d t / endpoint d t = (survivalCount d t:ℝ) / endpointCount d t := by
  have hb := count_bounds hd ht
  refine ⟨lt_of_lt_of_le (by positivity) (hb.1.trans hb.2),?_⟩
  unfold survival endpoint
  rw [div_div_div_cancel_right₀ (by positivity)]

end Collatz.Powers
