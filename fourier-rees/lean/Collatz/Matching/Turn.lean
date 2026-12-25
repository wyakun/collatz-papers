module

public import Collatz.Matching.Enumeration

/-!
# Turning a free pair is a symmetry, also at fixed words
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def turn (j : ℕ) (W : Word) : Word := W.image (Equiv.swap j (j+1))

variable {W : Word} {s S j k : ℕ}

lemma turn_iff : k ∈ turn j W ↔ Equiv.swap j (j+1) k ∈ W := by
  rw [turn,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa using ha
  intro h
  exact ⟨_,h,Equiv.swap_apply_self _ _ _⟩

@[simp] lemma turn_turn (j : ℕ) (W : Word) : turn j (turn j W) = W := by
  ext i
  rw [turn_iff,turn_iff,Equiv.swap_apply_self]

lemma turn_left : j ∈ turn j W ↔ j+1 ∈ W := by rw [turn_iff,Equiv.swap_apply_left]

lemma turn_right : j+1 ∈ turn j W ↔ j ∈ W := by rw [turn_iff,Equiv.swap_apply_right]

lemma turn_other (h₁ : k ≠ j) (h₂ : k ≠ j+1) : k ∈ turn j W ↔ k ∈ W := by
  rw [turn_iff,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma turn_fixed (h : j ∈ W ↔ j+1 ∈ W) : turn j W = W := by
  ext k
  by_cases he : k=j
  · subst k
    exact turn_left.trans h.symm
  by_cases hf : k=j+1
  · subst k
    exact turn_right.trans h
  exact turn_other he hf

def Free (S j : ℕ) := 0 < j ∧ j+1 < S

lemma kept (hj : Free S j) (hw : W ∈ words s S) : turn j W ∈ words s S := by
  obtain ⟨h₁,h₂,h₃⟩ := good.mp hw
  apply good.mpr
  refine ⟨?_,(card_image_of_injective W (Equiv.swap j (j+1)).injective).trans h₂,
    (turn_other hj.1.ne (by omega)).mpr h₃⟩
  intro i hi
  by_cases h : i=j ∨ i=j+1
  · exact mem_range.mpr (by have := hj.2; omega)
  exact h₁ ((turn_other (by omega) (by omega)).mp hi)

theorem symmetry (hs : 0 < s) (ht : s ≤ S) (hj : Free S j) :
    (sample hs ht).Symmetry (turn j) :=
  ⟨fun _ hw => kept hj hw,fun W _ => turn_turn j W,fun _ _ => rfl⟩

def Apart (j k : ℕ) := j+1 < k ∨ k+1 < j

def DisjointPairs (S : ℕ) (J : Finset ℕ) :=
  (∀ j ∈ J, Free S j) ∧ (∀ j ∈ J, ∀ k ∈ J, j ≠ k → Apart j k)

lemma unchanged (h : Apart j k) : (k ∈ turn j W ↔ k ∈ W) ∧
    (k+1 ∈ turn j W ↔ k+1 ∈ W) := by
  unfold Apart at h
  exact ⟨turn_other (by omega) (by omega),turn_other (by omega) (by omega)⟩

end

end Collatz.Matching
