module

public import Collatz.NearbyTotals.Transfer

/-!
# Turning the probability comparison into an exponential moment
-/

@[expose] public section

namespace Collatz.NearbyTotals

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks

noncomputable section

def bonus := (1:ℝ)/32

lemma score_ge (P : Prop) : 0 ≤ score P := by rw [score]; split <;> norm_num
lemma score_le (P : Prop) : score P ≤ 1 := by rw [score]; split <;> norm_num
lemma score_of {P : Prop} (h : P) : score P = 1 := ite_eq_left h

lemma exp_neg_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp x) (by linarith))
  nlinarith

lemma exp_pair {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    exp (x-y) ≤ 1+2*x-y/2 := by
  have he : exp x ≤ 1+2*x := by nlinarith [Exchange.exp_upper hx']
  rw [sub_eq_add_neg,exp_add]
  apply le_trans (mul_le_mul he (exp_neg_bound hy hy') (exp_pos _).le (by positivity))
  nlinarith

def prize (K : ℕ) (P Q : Prop) := bonus*score P - rate K*score Q

theorem linear (K : ℕ) (P Q : Prop) :
    exp (prize K P Q) ≤ 1 + (1/16:ℝ)*score P - (rate K/2)*score Q := by
  have h₁ : 0 ≤ bonus*score P := mul_nonneg (by norm_num [bonus]) (score_ge _)
  have h₂ : bonus*score P ≤ 1/2 := by rw [bonus]; linarith [score_le P]
  have h₃ : 0 ≤ rate K*score Q := mul_nonneg (rate_pos K).le (score_ge _)
  have h₄ := (mul_le_mul_of_nonneg_right (rate_le K) (score_ge Q)).trans
    ((one_mul (score Q)).le.trans (score_le Q))
  exact (exp_pair h₁ h₂ h₃ h₄).trans_eq (by unfold bonus; ring)

end

end Collatz.NearbyTotals
