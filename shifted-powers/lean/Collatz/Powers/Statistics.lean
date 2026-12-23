module

public import Collatz.Powers.Shells
public import Collatz.Powers.Descent

/-!
# Counts of individual words and of the two descent events

The finite formula can be used directly with an event indicator. In
particular the all-odd word receives no contribution from the earlier
shells, even when the subsequent run of zeros is truncated.
-/

@[expose] public section

namespace Collatz.Powers

open Function Finset

open Classical

variable {d t k q r j : ℕ}

/-- Suffix attachment is injective, including when the suffix is empty. -/
theorem fill_injective (t q r : ℕ) : Injective (fill t q r) := by
  intro b c he
  funext i
  let v : Fin t := ⟨i.val+(q+r),by omega⟩
  have hv := congrFun he v
  unfold fill at hv
  have h1 : ¬v.val < q := by dsimp [v]; omega
  have h2 : ¬v.val < q+r := by dsimp [v]; omega
  simp only [ite_eq_right h1,dite_eq_right h2] at hv
  have hv' : (⟨v.val-(q+r),by dsimp [v];omega⟩ : Fin (t-(q+r))) = i :=
    Fin.ext (Nat.add_sub_cancel _ _)
  rwa [hv'] at hv

theorem ones_fill (b : Bits (t-(q+r))) (hj : j ≤ t) :
    ones (fill t q r b) j = min j q + ones b (j-(q+r)) := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    rw [ones_succ _ hj,ih (by omega)]
    by_cases h : j < q
    · simp [fill,h,show j+1-(q+r) = 0 by omega,show j-(q+r) = 0 by omega]
      omega
    by_cases h' : j < q+r
    · simp [fill,h,h',show j+1-(q+r) = 0 by omega,show j-(q+r) = 0 by omega]
      omega
    have hl : j-(q+r) < t-(q+r) := by omega
    rw [show j+1-(q+r) = j-(q+r)+1 by omega,ones_succ b hl]
    simp [fill,h,h',min_eq_right (by omega : q ≤ j),min_eq_right (by omega : q ≤ j+1),
      Nat.add_assoc]

lemma ones_allOdd (hj : j ≤ t) : ones (allOdd t) j = j := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    rw [ones_succ _ hj,ih (by omega)]
    rfl

lemma allOdd_safe (t : ℕ) : Safe (allOdd t) := by
  intro j hj hj'
  rw [ones_allOdd hj']
  exact Nat.pow_lt_pow_left (by decide) hj.ne'

lemma pattern_not_allOdd (hd : 0 < d) (hk : k < cutoff d t) (b : Bits (free d k t)) :
    pattern d k t b ≠ allOdd t := by
  have h : d*k < t := lt_of_not_ge (fun h => hk.not_ge ((cutoff_iff hd).mpr h))
  intro he
  have := congrFun he (⟨d*k,h⟩ : Fin t)
  have hp := zeros_pos d
  simp [pattern,fill,allOdd,hp] at this

/-- Number of actual parameters in a word event. -/
noncomputable def eventCount (d t : ℕ) (P : Bits t → Prop) : ℕ :=
  ((block t).filter (fun m => P (wordAt d t m))).card

noncomputable def shellCount (d k t : ℕ) (P : Bits t → Prop) : ℕ :=
  ((univ : Finset (Bits (free d k t))).filter (fun b => P (pattern d k t b))).card

theorem event_law (hd : 0 < d) (t : ℕ) (P : Bits t → Prop) :
    eventCount d t P =
      (∑ k ∈ range (cutoff d t), 2^(t-k-1-free d k t)*shellCount d k t P) +
      (if P (allOdd t) then 2^(t-cutoff d t) else 0) := by
  simpa only [eventCount,shellCount,contribution,card_filter,mul_ite,mul_one,mul_zero]
    using word_distribution hd t (fun w => if P w then 1 else 0)

theorem pure_count (hd : 0 < d) (t : ℕ) :
    eventCount d t (fun w => w = allOdd t) = 2^(t-cutoff d t) := by
  rw [event_law hd,sum_eq_zero]
  · simp
  intro k hk
  simp [shellCount,pattern_not_allOdd hd (mem_range.mp hk)]

/-- The numerator of the first-descent survival probability. -/
noncomputable def survivalCount (d t : ℕ) :=
  ((block t).filter fun m => Survives (m^d-1) t).card

/-- The numerator of the endpoint probability, allowing previous descents. -/
def endpointCount (d t : ℕ) :=
  ((block t).filter fun m => m^d-1 < T^[t] (m^d-1)).card

theorem survival_event (hd : 2 ≤ d) (ht : 0 < t) :
    survivalCount d t = eventCount d t Safe := by
  unfold survivalCount eventCount
  congr 1
  apply filter_congr
  intro m hm
  exact actual_survival hd ht (mem_Ico.mp hm).1

theorem endpoint_event (hd : 2 ≤ d) (ht : 0 < t) :
    endpointCount d t = eventCount d t High := by
  unfold endpointCount eventCount
  congr 1
  apply filter_congr
  intro m hm
  exact actual_endpoint hd ht (mem_Ico.mp hm).1

theorem count_bounds (hd : 2 ≤ d) (ht : 0 < t) :
    2^(t-cutoff d t) ≤ survivalCount d t ∧ survivalCount d t ≤ endpointCount d t := by
  rw [survival_event hd ht,endpoint_event hd ht]
  have hm : ∀ P Q : Bits t → Prop, (∀ b, P b → Q b) → eventCount d t P ≤ eventCount d t Q :=
    fun _ _ h => card_le_card (fun i hi => by
      obtain ⟨hm,hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm,h _ hp⟩)
  rw [← pure_count (by omega : 0 < d)]
  exact ⟨hm _ _ (fun _ h => h.symm ▸ allOdd_safe t),hm _ _ (fun _ h => h.high ht)⟩

end Collatz.Powers
