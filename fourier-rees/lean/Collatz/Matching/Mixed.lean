module

public import Collatz.Matching.Single

/-!
# A common formula for the two directions and the fixed points
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {W : Word} {s S j k : ℕ}

def Backward (W : Word) (j : ℕ) := j ∉ W ∧ j+1 ∈ W

def Mixed (W : Word) (j : ℕ) := Forward W j ∨ Backward W j

lemma reversed (h : Backward W j) : Forward (turn j W) j :=
  ⟨turn_left.mpr h.2,fun he => h.1 (turn_right.mp he)⟩

lemma equal_pair (h : ¬ Mixed W j) : turn j W = W := by
  apply turn_fixed
  unfold Mixed Forward Backward at h
  tauto

/-- The uncentered change for a forward exchange depends on its rank
and start, up to one integral period. -/
def Formula (s S : ℕ) (x : Word → ℝ) (f : ℕ → ℕ → ℝ) :=
  ∀ W ∈ words s S, ∀ j, Free S j → Forward W j →
    ∃ z : ℤ, x (turn j W) - x W = f (rank W j) j + z

open Classical in
def change (f : ℕ → ℕ → ℝ) (W : Word) (j : ℕ) : ℝ :=
  if Forward W j then f (rank W j) j
  else if Backward W j then -f (rank W j) j else 0

variable {x : Word → ℝ} {f : ℕ → ℕ → ℝ}

lemma Formula.change_eq (e : Formula s S x f) (hw : W ∈ words s S) (hj : Free S j) :
    ∃ z : ℤ, x (turn j W) - x W = change f W j + z := by
  unfold change
  split
  · rename_i h
    exact e W hw j hj h
  split
  · rename_i h
    obtain ⟨z,hz⟩ := e (turn j W) (kept hj hw) j hj (reversed h)
    rw [turn_turn,rank_same] at hz
    exact ⟨-z,by rw [Int.cast_neg];linarith only [hz]⟩
  have h : ¬Mixed W j := by unfold Mixed;tauto
  exact ⟨0,by rw [equal_pair h,sub_self,Int.cast_zero,zero_add]⟩

lemma change_turn (h : Apart j k) :
    change f (turn j W) k = change f W k := by
  have h₁ := unchanged (W := W) h
  have h₂ : k ≠ j+1 := by unfold Apart at h; omega
  have hf : Forward (turn j W) k ↔ Forward W k := by simp only [Forward,h₁.1,h₁.2]
  have hb : Backward (turn j W) k ↔ Backward W k := by simp only [Backward,h₁.1,h₁.2]
  unfold change
  rw [rank_turn h₂]
  by_cases he : Forward W k
  · rw [ite_eq_left he,ite_eq_left (hf.mpr he)]
  rw [ite_eq_right he,ite_eq_right (mt hf.mp he)]
  by_cases hh : Backward W k
  · rw [ite_eq_left hh,ite_eq_left (hb.mpr hh)]
  rw [ite_eq_right hh,ite_eq_right (mt hb.mp hh)]

lemma Formula.independent (e : Formula s S x f) (hw : W ∈ words s S)
    (hj : Free S j) (hk : Free S k) (h : Apart j k) :
    half (x (turn k (turn j W))-x (turn j W)) = half (x (turn k W)-x W) := by
  obtain ⟨_,ha⟩ := e.change_eq (kept hj hw) hk
  obtain ⟨_,hb⟩ := e.change_eq hw hk
  rw [ha,hb,half_period,half_period,change_turn h]

end

end Collatz.Matching
