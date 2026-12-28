module

public import Records.Accumulated

/-! The critical tilt in binary time. The logarithmic coordinate level is measured in units of log 3. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Collatz.Bridge (decay decay_pos)

def P := log Rates.slope - log (1-Rates.slope)
def p := P / log 3
def critical := -log (1-Rates.slope) / log 2
def price (s : ℝ) := exp (-s * log 2)
def distance (n S : ℕ) := (n:ℝ)-S*Rates.slope
def scaleAt (s : ℝ) (n : ℕ) := exp ((theta-s) * log 3 * n)
def orderAt (s : ℝ) (n : ℕ) := scaleAt s n * decay n

lemma log2pos : 0 < log 2 := log_pos (by norm_num)
lemma log3pos : 0 < log 3 := log_pos (by norm_num)

lemma P_pos : 0 < P := sub_pos.mpr
  (log_lt_log slope_bias.compl.1 (by linarith [slope_bounds.1]))

lemma P_lt : P < log 3 := by
  have h := log_lt_log slope_bias.1
    (show Rates.slope < 3 * (1-Rates.slope) by linarith [slope_bounds.2])
  rw [log_mul (by norm_num) slope_bias.compl.1.ne'] at h
  exact sub_lt_iff_lt_add.mpr h

lemma p_bias : Bias p := ⟨div_pos P_pos log3pos, (div_lt_one log3pos).mpr P_lt⟩

lemma theta_pos : 0 < theta := div_pos (neg_pos.mpr (add_neg
  (mul_neg_of_pos_of_neg slope_bias.1 (log_neg slope_bias.1 slope_bias.2))
  (mul_neg_of_pos_of_neg slope_bias.compl.1 (log_neg slope_bias.compl.1 slope_bias.compl.2)))) log2pos

lemma slope_log : Rates.slope * log 3 = log 2 := div_mul_cancel₀ _ log3pos.ne'

lemma identity : theta * log 2 + P * Rates.slope = -log (1-Rates.slope) := by
  rw [theta,div_mul_cancel₀ _ log2pos.ne',P]
  ring

lemma critical_eq : critical = theta + p := by
  rw [critical,div_eq_iff log2pos.ne',← identity,add_mul,p]
  congr 1
  rw [Rates.slope]
  ring

lemma one_lt_critical : 1 < critical := by
  rw [critical,lt_div_iff₀ log2pos,one_mul]
  have h := log_lt_log slope_bias.compl.1
    (show 1-Rates.slope < (2:ℝ)⁻¹ by linarith [slope_bounds.1])
  rw [log_inv] at h
  linarith

lemma price_eq (s : ℝ) : price s = (2:ℝ)^(-s) := by
  rw [price,rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm]

lemma price_pos (s : ℝ) : 0 < price s := exp_pos _

lemma price_lt {s : ℝ} (hs : 0 < s) : price s < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) log2pos)

lemma crit_price : price critical = 1-Rates.slope := by
  rw [price,neg_mul,critical,div_mul_cancel₀ _ log2pos.ne',neg_neg,exp_log slope_bias.compl.1]

lemma price_pow (s : ℝ) (k : ℕ) : price s ^ k = exp (-s*log 2*k) := by
  rw [mul_comm _ (k:ℝ),exp_nat_mul,price]

lemma tilt {n S : ℕ} (h : n ≤ S) :
    wordMass n S = price theta ^ S * exp (P * distance n S) := by
  rw [← exp_log (wordMass_pos n S),wordMass,log_mul (pow_pos slope_bias.1 _).ne'
    (pow_pos slope_bias.compl.1 _).ne',log_pow,log_pow,Nat.cast_sub h,price_pow,← exp_add]
  congr 1
  unfold distance
  have hp : log Rates.slope-log (1-Rates.slope) = P := rfl
  linear_combination (S:ℝ)*identity + (n:ℝ)*hp

lemma tilt_bit {S : ℕ} (w : Bits S) :
    wt slope w = price theta ^ S * exp (P * level w S) := by
  rw [level_last]
  exact tilt (count_le w)

lemma reprice (s : ℝ) (n S : ℕ) :
    price s ^ S = scaleAt s n * price theta ^ S *
      exp ((s-theta)*log 3*distance n S) := by
  rw [price_pow,scaleAt,price_pow,← exp_add,← exp_add]
  congr 1
  unfold distance
  linear_combination (S:ℝ)*(s-theta)*slope_log

lemma scaleAt_pos (s : ℝ) (n : ℕ) : 0 < scaleAt s n := exp_pos _
lemma orderAt_pos (s : ℝ) (n : ℕ) : 0 < orderAt s n :=
  mul_pos (scaleAt_pos s n) (decay_pos n)

lemma scale_rpow (s : ℝ) (n : ℕ) : scaleAt s n = (3:ℝ)^((theta-s)*n) := by
  rw [scaleAt,rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  congr 1
  ring

lemma order_one (n : ℕ) : orderAt 1 n = Energy.lambda^n * decay n := by
  rw [orderAt,scale_rpow,rpow_mul_natCast (by norm_num : (0:ℝ)≤3),Energy.lambda]

lemma order_theta (n : ℕ) : orderAt theta n = decay n := by
  simp [orderAt,scaleAt]

end
end Collatz.Weights
