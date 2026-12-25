module

public import Collatz.SparseMoment.Weights

/-!
# Canceling the full penalty by a convex combination
-/

@[expose] public section

namespace Collatz.SparseMoment

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open Opening (discount scale)
open NearbyTotals (bonus)

noncomputable section

variable {β p : ℝ}

lemma compare (hβ : 0 < β) (hp : Bias p) (J W P : ℝ) (hw : 0 ≤ W) :
    -(β*p)*W + 2*(amount β*p*J) ≤
      1 + (r β p * (Opening.scale*J - discount*W - P) +
        s β * ((bonus*p*P - 200*p*W - 20*bonus)/20)) := by
  have h : 825*q β ≤ β := by linarith only [q_bound β,q_pos hβ]
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg hp.1.le hw)
  rw [r,s,amount,bonus,discount]
  linarith only [hh,q_le β]

lemma blend {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ 1) (x y : ℝ) :
    exp (a*x + b*y) ≤ 1+exp x+exp y := by
  let z := a*x+b*y
  have ht := mul_le_mul_of_nonneg_left (Opportunities.exp_tangent z 0)
    (sub_nonneg.mpr h)
  rw [exp_zero,mul_one] at ht
  have he : exp z ≤ 1-(a+b)+a*exp x+b*exp y := by
    have hx := mul_le_mul_of_nonneg_left (Opportunities.exp_tangent z x) ha.le
    have hy := mul_le_mul_of_nonneg_left (Opportunities.exp_tangent z y) hb.le
    unfold z at *
    linarith only [hx,hy,ht]
  refine he.trans (add_le_add (add_le_add (by linarith)
    (mul_le_of_le_one_left (exp_pos _).le (by linarith)))
    (mul_le_of_le_one_left (exp_pos _).le (by linarith)))

end

end Collatz.SparseMoment
