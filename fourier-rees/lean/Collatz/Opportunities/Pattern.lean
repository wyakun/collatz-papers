module

public import Collatz.Opportunities.Local

/-!
# Prescribing a selected pair at a bounded offset
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Rees Precision

/-- Read j ones, then zeros up to offset k, then a single one with
all other positions zero. Use the same word as the mask. -/
def trial (j k : ℕ) : Bits 30 := fun r => decide (r.val < j ∨ r.val = k)

variable {i l j k a b : ℕ}

lemma trial_bit {t : ℕ} (h : t < 30) :
    letter (trial j k) t = true ↔ t < j ∨ t = k := by
  simp [letter,h,trial]

lemma trial_count (hj : j ≤ k) (_hk : k < 29) (t : ℕ) (ht : t ≤ 30) :
    ones (trial j k) t = min t j + if k < t then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [add_one _ ht,ih (by omega)]
    by_cases h : t < j ∨ t = k
    · rw [(trial_bit ht).mpr h,Bool.toNat_true]
      split_ifs <;> omega
    have he : letter (trial j k) t = false := by
      simpa using mt (trial_bit ht).mp h
    rw [he,Bool.toNat_false]
    split_ifs <;> omega

lemma trial_total (hj : j ≤ k) (hk : k < 29) : count (trial j k) = j+1 := by
  rw [count,trial_count hj hk _ le_rfl]
  split <;> omega

theorem trial_hit (hj : j ≤ k) (hk : k < 29)
    (he : markedAt a b (i-j) (l+k)) :
    hasMark a b i l (trial j k) (trial j k) := by
  have h₁ : letter (trial j k) k = true := (trial_bit (by omega)).mpr (.inr rfl)
  have h₂ : letter (trial j k) (k+1) = false := by
    simpa using mt (trial_bit (j := j) (k := k) (by omega : k+1 < 30)).mp (by omega)
  refine ⟨k,hk,by simp [mixed,h₁,h₂],h₁,h₂,?_⟩
  rw [trial_count hj hk k (by omega),min_eq_right hj,ite_eq_right (lt_irrefl _),add_zero]
  exact he

lemma from_odd (hab : (a,b) ≠ (0,0)) (hi : 0 < i)
    (ho : ¬(2:ℤ) ∣ deltaW i l) :
    markedAt a b i l ∨ markedAt a b i (l+1) := by
  by_cases h : b = 0
  · have ha : a ≠ 0 := fun e => hab (Prod.ext e h)
    by_cases hv : (3:ℤ) ∣ deltaZ i l
    · exact .inr (.inr ⟨h,ha,odd_step_unit hi ho hv⟩)
    exact .inl (.inr ⟨h,ha,hv⟩)
  exact .inl (.inl ⟨h,ho⟩)

lemma extend_trial (hab : (a,b) ≠ (0,0)) (hi : j < i) (hj : j ≤ k)
    (hk : k ≤ 27) (ho : ¬(2:ℤ) ∣ deltaW (i-j) (l+k)) :
    ∃ w : Bits 30, count w = j+1 ∧ hasMark a b i l w w := by
  rcases from_odd hab (by omega : 0 < i-j) ho with h|h
  · exact ⟨_,trial_total hj (by omega),trial_hit hj (by omega) h⟩
  exact ⟨_,trial_total (k := k+1) (by omega) (by omega),
    trial_hit (by omega) (by omega) h⟩

theorem sparse_trial (hab : (a,b) ≠ (0,0)) (hi : 29 ≤ i)
    (ho : ¬(2:ℤ) ∣ deltaW i l) :
    ∃ w : Bits 30, count w = 1 ∧ hasMark a b i l w w :=
  extend_trial (i := i) (l := l) (j := 0) (k := 0) hab (by omega) (by omega) (by omega) ho

theorem compact_trial (hab : (a,b) ≠ (0,0)) (h : δ < x i l) :
    ∃ w : Bits 30, hasMark a b i l w w := by
  obtain ⟨hi,hw⟩ := white h
  rcases opportunity hi hw with ⟨j,hj,ho⟩|⟨j,hj,ho⟩
  · obtain ⟨w,_,he⟩ := extend_trial hab (by omega : j < i) le_rfl hj ho
    exact ⟨w,he⟩
  obtain ⟨w,_,he⟩ := extend_trial (l := l) (k := j+1) hab (by omega : j < i)
    (by omega) (by omega) ho
  exact ⟨w,he⟩

end

end Collatz.Opportunities
