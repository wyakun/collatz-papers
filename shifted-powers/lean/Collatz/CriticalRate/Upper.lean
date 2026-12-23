module

public import Collatz.CriticalRate.Solution
public import Collatz.FixedPrefix.Odds

/-!
# A finite exponential bound before summing the polynomial shells
-/

@[expose] public section

namespace Collatz.CriticalRate

open Rates Set Real

noncomputable section

open Finset Classical FixedPrefix SquareProfile Powers

variable {q : ℝ} {m n t : ℕ}

lemma weight_log (hq : Tilt q) (L k : ℕ) :
    B q^L * Z q^k = exp (-(L:ℝ)*log (2*(1-q)) - k*oddsLog q) := by
  have hp := hq.bias.1
  have hm := hq.bias.compl.1
  rw [show B q ^ L = exp ((L:ℝ)*log (B q)) by rw [exp_nat_mul,exp_log hq.bpos],
    show Z q ^ k = exp ((k:ℝ)*log (Z q)) by rw [exp_nat_mul,exp_log hq.odds.1],← exp_add]
  congr 1
  rw [B,Z,oddsLog,log_div one_ne_zero (by positivity),log_one,log_div hm.ne' hp.ne',
    log_div hp.ne' hm.ne']
  ring

lemma linear_score (hq : Bias q) (u : ℝ) :
    score u q = log (2*(1-q)) + u*oddsLog q := by
  rw [shift hq u 0]
  simp [score]

def bound (q β : ℝ) (n m t : ℕ) :=
  exp (-(t:ℝ)*score slope q + n*score β q + ((m:ℝ)-n*β)*oddsLog q)

theorem word_bound (hq : Tilt q) (ht : n ≤ t) (β : ℝ) (w : Bits (t-n))
    (he : bar t ≤ m+count w) :
    (1:ℝ)/2^(t-n) ≤ bound q β n m t * wt q w := by
  have hh := (bar_iff _ _).mp he
  rw [Nat.cast_add] at hh
  rw [← fair_word hq w,weight_log hq,bound,linear_score hq.bias slope,linear_score hq.bias β]
  apply mul_le_mul_of_nonneg_right _ (wt_pos hq.bias _).le
  rw [exp_le_exp,Nat.cast_sub ht]
  linarith only [mul_le_mul_of_nonneg_right hh.le (odds_nonneg hq.bias hq.1.le)]

/-- The prescribed word may even fail a prefix test. It suffices to
bound the probability of meeting the final threshold. -/
theorem suffix_upper (hq : Tilt q) (ht : n ≤ t) (β : ℝ) (c : Condition) (m : ℕ) :
    chance c n m t ≤ bound q β n m t := by
  have hb : 0 < bound q β n m t := exp_pos _
  calc
    _ ≤ bound q β n m t * prob (n := t-n) q (keep c n m t) := by
      rw [chance,fair,prob_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : keep c n m t w
      · rw [ite_eq_left hw,ite_eq_left hw]
        exact word_bound hq ht β w hw.1
      simp [hw]
    _ ≤ _ := mul_le_of_le_one_right hb.le (prob_le_one hq.bias _)

end

end Collatz.CriticalRate
