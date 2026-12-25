module

public import Collatz.Sliding.Merge

/-!
# A potential for restarting in the middle of a black run
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

open RunCost

def potential (w : ℕ → Bool) (n : ℕ) := cost w n + gap w n

lemma charge_diff {i j : ℕ} (h : i ≤ j) :
    charge j + (i:ℝ) ≤ charge i + (j:ℝ) := by
  have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+(j:ℝ))/(1+i))
  rw [Real.log_div (by positivity) (by positivity)] at h₁
  have h₂ : (1+(j:ℝ))/(1+i) ≤ 1+(j-i) := by
    rw [div_le_iff₀ (by positivity)]
    have hi : (i:ℝ) ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr hi)]
  unfold charge
  linarith

lemma charge_upper (j : ℕ) : charge j ≤ (j:ℝ)+1 := by
  unfold charge
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(j:ℝ))]

lemma potential_step (w : ℕ → Bool) (n : ℕ) :
    potential w (n+1) ≤ potential w n + 1 := by
  rw [potential,cost_succ,gap,RunCost.bill,potential]
  split
  · push_cast
    linarith [charge_upper (gap w n)]
  push_cast
  linarith

lemma potential_add (w : ℕ → Bool) (m n : ℕ) :
    potential w (m+n) ≤ potential w m + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,← add_assoc]
    exact (potential_step w _).trans (add_le_add ih le_rfl)

end

end Collatz.Opening
