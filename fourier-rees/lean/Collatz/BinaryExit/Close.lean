module

public import Collatz.BinaryExit.Margin

/-!
# Probability of the exceptional interval
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p : ℝ}

theorem near_mean (hp : Bias p) (n : ℕ) (X : ℤ) (u K i : ℕ) :
    E p (fun x : Bits n => near X u K i (count x)) ≤ (width K i:ℝ) / sd p n := by
  by_cases he : ∃ q, ¬Tiny X u K q
  · let b := Nat.find he
    let S := Ico b (b+width K i)
    let f (t : ℕ) (x : Bits n) : ℝ := if count x = t then 1 else 0
    have hm (x : Bits n) : near X u K i (count x) ≤ ∑ j ∈ S, f j x := by
      unfold near
      split
      · rename_i h
        have hj : count x ∈ S :=
          mem_Ico.mpr ⟨Nat.find_min' he h.1,spread (Nat.find_spec he) h.2⟩
        simpa [f] using (single_le_sum
          (f:=fun j => f j x) (fun _ _ => by unfold f; split <;> norm_num) hj)
      apply sum_nonneg
      intro j _
      unfold f; split <;> norm_num
    refine (E_mono hp hm).trans ?_
    rw [E_sum]
    have ht : ∀ t ∈ S, E p (f t) ≤ 1 / sd p n := fun t _ => by
      apply le_trans _ (atom_bound hp n t)
      unfold atom prob
      apply E_mono hp
      intro x
      by_cases h : count x = t <;> simp [f,h]
    refine (sum_le_sum ht).trans ?_
    simp [S,Nat.card_Ico,div_eq_mul_inv]
  push Not at he
  have h : ∀ j, near X u K i j = 0 := by simp [near,he]
  simp only [h,E_const]
  exact div_nonneg (by positivity) (sd_pos hp n).le

end

end Collatz.BinaryExit
