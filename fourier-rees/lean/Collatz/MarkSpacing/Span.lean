module

public import Collatz.MarkSpacing.Spacing

/-!
# Counting separated times inside an interval
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {α : Type}

/-- Packing at a prescribed minimum distance in a bounded interval. -/
lemma interval_count (f : α → ℝ) (S : Finset α) {l a b : ℝ}
    (h : ∀ i ∈ S, a ≤ f i ∧ f i ≤ b) (hs : S.Nonempty)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → l ≤ |f i-f j|) :
    S.card * l ≤ b-a+l := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    obtain ⟨i,hi,hm⟩ := S.exists_max_image f hs
    have hc : (S.card:ℝ) = ((S.erase i).card:ℝ)+1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [hc]
    rcases (S.erase i).eq_empty_or_nonempty with he|he
    · rw [he,card_empty,Nat.cast_zero]
      linarith only [(h i hi).1,(h i hi).2]
    have hw (j : α) (hj : j ∈ S.erase i) : a ≤ f j ∧ f j ≤ b-l := by
      obtain ⟨hj',hjs⟩ := mem_erase.mp hj
      have hx := hd i hi j hjs (Ne.symm hj')
      rw [abs_of_nonneg (sub_nonneg.mpr (hm j hjs))] at hx
      exact ⟨(h j hjs).1,by linarith only [hx,(h i hi).2]⟩
    have hp := ih (S.erase i) (erase_ssubset hi) hw he
      (fun j hj k hk => hd j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    linarith only [hp]

theorem span_count (f : α → ℝ) (S : Finset α) {l b : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b)
    (h : ∀ i ∈ S, ∀ j ∈ S, |f i-f j| ≤ b)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → l ≤ |f i-f j|) :
    S.card * l ≤ b+l := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa only [card_empty,Nat.cast_zero,zero_mul] using add_nonneg hb hl
  obtain ⟨i,hi,hm⟩ := S.exists_min_image f hs
  have ht (j : α) (hj : j ∈ S) : f i ≤ f j ∧ f j ≤ f i+b :=
    ⟨hm j hj,by linarith only [(abs_le.mp (h j hj i hi)).2]⟩
  have := interval_count f S ht hs hd
  linarith only [this]

end

end Collatz.MarkSpacing
