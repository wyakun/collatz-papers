module

public import Collatz.Reversal.Supremum

/-!
# An explicit exponential comparison for every bias below the slope
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

def gap (q : ℝ) := slope-q

def eta (q : ℝ) := (q*exp (gap q)+(1-q))/exp (slope*gap q)

def price (q u : ℝ) := exp (-(gap q)*u)

variable {q u : ℝ}

theorem eta_bias (hq : Bias q) (hl : q < slope) : Bias (eta q) := by
  have hq' := hq.1
  have hp := hq.compl.1
  have h : 0 < gap q := sub_pos.mpr hl
  have h' : gap q < 1 := by rw [gap]; linarith [slope_bias.2]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |gap q| ≤ 1 by rw [abs_of_pos h]; exact h'.le))).2
  rw [Bias,eta]
  constructor
  · positivity
  rw [div_lt_one (exp_pos _)]
  have h₁ := mul_le_mul_of_nonneg_left he hq.1.le
  have h₂ := mul_lt_mul_of_pos_right hq.2 (sq_pos_of_pos h)
  have h₃ : slope*gap q = q*gap q + gap q^2 := by unfold gap; ring
  linarith only [h₁,h₂,h₃,add_one_le_exp (slope*gap q)]

lemma price_closed (hl : q < slope) (hu : u ≤ 0) : 1 ≤ price q u :=
  one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_pos.mpr hl).le) hu)

lemma price_pos (q u : ℝ) : 0 < price q u := exp_pos _

theorem price_step (q u : ℝ) :
    q*price q (u+slope-1) + (1-q)*price q (u+slope) = eta q*price q u := by
  have he : price q (u+slope) = price q u/exp (slope*gap q) := by
    rw [price,price,← exp_sub]
    congr 1
    ring
  have hh : price q (u+slope-1) = exp (gap q)*price q (u+slope) := by
    rw [price,price,← exp_add]
    congr 1
    ring
  rw [hh,he,eta]
  ring

theorem price_drop (hq : Bias q) (hl : q < slope) (u : ℝ) :
    q*price q (u+slope-1) + (1-q)*price q (u+slope) ≤ price q u := by
  rw [price_step]
  exact mul_le_of_le_one_left (price_pos _ _).le (eta_bias hq hl).2.le

end

end Collatz.Reversal
