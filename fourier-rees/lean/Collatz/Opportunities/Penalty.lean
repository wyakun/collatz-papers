module

public import Collatz.Opportunities.Increment

/-!
# Separating reward, drift, and the loss from a successful pair
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {p t y r γ d c : ℝ}

lemma rebate_bound (hy : -(1/16:ℝ) ≤ y) (hg : 0 < γ) (Q : Prop) :
    exp (y-2*γ*flag Q) ≤ exp y - rebate γ * flag Q := by
  by_cases h : Q
  · rw [yes h,mul_one,mul_one,sub_eq_add_neg,Real.exp_add,rebate]
    have he : 1/2 ≤ exp y := (show 1/2 ≤ y + 1 by linarith).trans (add_one_le_exp y)
    have ht : exp (-(2*γ)) < 1 := exp_lt_one_iff.mpr (by linarith)
    nlinarith
  rw [no h,mul_zero,mul_zero,sub_zero,sub_zero]

lemma premium_bound (hu : y ≤ 1/16) (hc : 0 < c) (hc' : c ≤ 1/5) (P : Prop) :
    exp (y+c*flag P) ≤ exp y + 4*c*flag P := by
  by_cases h : P
  · rw [yes h,mul_one,mul_one,Real.exp_add]
    have h2 : exp y ≤ 2 :=
      (exp_le_exp.mpr hu).trans ((exp_upper (by norm_num) (by norm_num)).trans (by norm_num))
    exact (mul_le_mul_of_nonneg_left (exp_upper hc.le hc') (exp_pos y).le).trans
      (by nlinarith)
  rw [no h,mul_zero,mul_zero,add_zero,add_zero]

def score (a b : ℕ) (γ t c : ℝ) : Score 30 := fun i l w z =>
  changeAt t i l w + c*prize i l w - 2*γ*mark a b i l w z

lemma Budget.point (h : Budget r γ d c) (ht : 0 ≤ t) (hu : t ≤ 1/16)
    (a b i l : ℕ) (w z : Bits 30) :
    exp (score a b γ t c i l w z) ≤ exp (changeAt t i l w) +
      4*c*prize i l w - rebate γ * mark a b i l w z := by
  have hh := change_bounds ht i l w
  have h0 : -(1/16:ℝ) ≤ changeAt t i l w + c*prize i l w := by
    have hn : 0 ≤ prize i l w := flag_nn _
    linarith only [hu,hh.1,mul_nonneg h.gain.le hn]
  apply (rebate_bound h0 h.pos (hasMark a b i l w z)).trans
  exact sub_le_sub (premium_bound (hh.2.trans hu) h.gain h.c_small
    (Precision.δ < x i l ∧ mixed w 0)) le_rfl

theorem Budget.decompose (h : Budget r γ d c) (hp : Bias p)
    (ht : 0 ≤ t) (hu : t ≤ 1/16) (a b i l : ℕ) :
    pair p (fun w z => exp (score a b γ t c i l w z)) ≤
      driftMean p t i l + 4*c*E p (prize i l) - rebate γ * pair p (mark a b i l) := by
  apply (pair_mono hp (h.point ht hu a b i l)).trans_eq
  rw [pair_sub,pair_add,pair_mul,pair_mul,pair_free,pair_free]
  rfl

end

end Collatz.Opportunities
