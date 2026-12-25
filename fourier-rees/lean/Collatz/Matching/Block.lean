module

public import Collatz.Matching.Mixed

/-!
# Using a deterministic matching for character cancellation
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {W : Word} {s S j : ℕ} {x : Word → ℝ} {f : ℕ → ℕ → ℝ} {δ : ℝ}

lemma away_add {y : ℝ} (h : Away y δ) (z : ℤ) : Away (y+z) δ := by
  intro k
  have he := h (k-z)
  rw [Int.cast_sub] at he
  rwa [show y + z - k = y - ((k:ℝ)-z) by ring]

lemma away_neg {y : ℝ} (h : Away y δ) : Away (-y) δ := by
  intro k
  have he := h (-k)
  rw [Int.cast_neg,sub_neg_eq_add] at he
  rw [show -y-k = -(y+(k:ℝ)) by ring,abs_neg]
  exact he

def success (f : ℕ → ℕ → ℝ) (δ : ℝ) (W : Word) (j : ℕ) :=
  Mixed W j ∧ Away (f (rank W j) j) δ

lemma Formula.successful (e : Formula s S x f) (hw : W ∈ words s S)
    (hj : Free S j) (h : success f δ W j) : Away (x (turn j W)-x W) δ := by
  obtain ⟨z,hz⟩ := e.change_eq hw hj
  rw [hz]
  apply away_add
  unfold change
  split
  · exact h.2
  rename_i hn
  rw [ite_eq_left (h.1.resolve_left hn)]
  exact away_neg h.2

variable {J : Finset ℕ}

/-- Each pair need only be charged when the stated implication holds. -/
theorem Formula.selected (e : Formula s S x f) (hs : 0 < s) (ht : s ≤ S)
    (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2)
    (ok : Word → ℕ → Prop)
    (hh : ∀ W ∈ words s S, ∀ j ∈ J, ok W j → Away (x (turn j W)-x W) δ) :
    ‖(sample hs ht).coefficient x‖ ≤
      (sample hs ht).mean (fun W => Real.exp (-rate δ * hits J (ok W))) :=
  (sample hs ht).cancel x turn J ok hd hu (fun j hj => symmetry hs ht (hm.1 j hj))
    (fun j hj k hk hne _ hw => e.independent hw (hm.1 j hj) (hm.1 k hk)
      (hm.2 j hj k hk hne)) hh

theorem Formula.bound (e : Formula s S x f) (hs : 0 < s) (ht : s ≤ S)
    (hm : DisjointPairs S J) (hd : 0 < δ) (hu : δ < 1/2) :
    ‖(sample hs ht).coefficient x‖ ≤ (sample hs ht).mean
      (fun W => Real.exp (-rate δ * hits J (success f δ W))) :=
  e.selected hs ht hm hd hu (success f δ) fun _ hw j hj => e.successful hw (hm.1 j hj)

end

end Collatz.Matching
