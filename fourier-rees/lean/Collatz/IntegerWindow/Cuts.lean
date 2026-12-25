module

public import Collatz.Precision.Uniform

/-!
# Half-open intervals cut at consecutive integers

Coordinates are measured in units of 2^S. Empty final pieces are
allowed. They cost at most the same as any other piece.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Finset Rees

noncomputable section

def tiles (a b : ℝ) := Ico ⌊a⌋₊ (⌊b⌋₊+1)

def clip (t : ℝ) (j : ℕ) := min 1 (max 0 (t-j))

def span (a b : ℝ) (j : ℕ) := clip b j - clip a j

def segment (a b : ℝ) (j : ℕ) (x : ℝ) := clip a j ≤ x ∧ x < clip b j

variable {a b x t : ℝ} {j : ℕ}

lemma clip_nn (t : ℝ) (j : ℕ) : 0 ≤ clip t j :=
  le_min zero_le_one (le_max_left _ _)

lemma clip_le (t : ℝ) (j : ℕ) : clip t j ≤ 1 := min_le_left _ _

lemma span_nn (h : a ≤ b) (j : ℕ) : 0 ≤ span a b j :=
  sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _)))

lemma segment_iff (hx : 0 ≤ x) (hy : x < 1) :
    segment a b j x ↔ a ≤ x+j ∧ x+j < b := by
  simp only [segment,clip,min_le_iff,lt_min_iff,max_le_iff,lt_max_iff,
    hx,hy,not_le.mpr hy,not_lt.mpr hx,false_or,true_and]
  exact and_congr sub_le_iff_le_add lt_sub_iff_add_lt

theorem mem_tiles (h : a ≤ x+j) (h' : x+j < b) (hx : 0 ≤ x) (hy : x < 1) :
    j ∈ tiles a b := by
  have ht : ⌊x+j⌋₊ = j := (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩
  rw [tiles,mem_Ico,Nat.lt_succ_iff,← ht]
  exact ⟨Nat.floor_mono h,Nat.floor_mono h'.le⟩

theorem pieces (ha : 0 ≤ a) (hab : a ≤ b) : ((tiles a b).card:ℝ) ≤ b-a+2 := by
  rw [tiles,Nat.card_Ico,Nat.cast_sub ((Nat.floor_mono hab).trans (Nat.le_succ _))]
  push_cast
  linarith [Nat.lt_floor_add_one a,Nat.floor_le (ha.trans hab)]

lemma clip_eq (t : ℝ) (j : ℕ) :
    clip t j = min t ((j+1:ℕ):ℝ) - min t (j:ℝ) := by
  rw [clip,Nat.cast_add,Nat.cast_one]
  rcases le_total t (j:ℝ) with h|h
  · rw [min_eq_left h,min_eq_left (show t ≤ (j:ℝ)+1 by linarith),
      max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,sub_self]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  rcases le_total t ((j:ℝ)+1) with h'|h'
  · rw [min_eq_left h',min_eq_right (by linarith : t-(j:ℝ) ≤ 1)]
  rw [min_eq_right h',min_eq_left (by linarith : (1:ℝ) ≤ t-j)]
  ring

lemma clip_sum (ha : 0 ≤ a) (hl : a ≤ t) (hr : t ≤ b) :
    ∑ j ∈ tiles a b, clip t j = t-⌊a⌋₊ := by
  simp_rw [clip_eq,tiles]
  rw [sum_Ico_sub (fun j : ℕ => min t (j:ℝ))
    ((Nat.floor_mono (hl.trans hr)).trans (Nat.le_succ _))]
  rw [min_eq_left, min_eq_right ((Nat.floor_le ha).trans hl)]
  push_cast
  exact hr.trans (Nat.lt_floor_add_one b).le

theorem span_sum (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ tiles a b, span a b j = b-a := by
  simp only [span,sum_sub_distrib,clip_sum ha hab le_rfl,clip_sum ha le_rfl hab,sub_sub_sub_cancel_right]

end

end Collatz.IntegerWindow
