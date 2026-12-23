module

public import Collatz.Rates.Main

/-!
# The score as a supporting line of the upper-tail cost
-/

@[expose] public section

namespace Collatz.CriticalRate

open Rates Set Real

noncomputable section

variable {q r u v β : ℝ}

def oddsLog (q : ℝ) := log (q/(1-q))

def upperCost (u : ℝ) := if u ≤ 1/2 then 0 else score u u

def threshold (β : ℝ) := rate 2 + (β-slope)*oddsLog slope

lemma half_bias : Bias (1/2) := by unfold Bias; norm_num

lemma fair_score (u : ℝ) : score u (1/2) = 0 := by norm_num [score]

lemma shift (hq : Bias q) (u v : ℝ) :
    score u q = score v q + (u-v)*oddsLog q := by
  have hp := hq.1
  have hn := hq.compl.1
  unfold score oddsLog
  rw [log_div hp.ne' hn.ne',log_mul (by norm_num) hp.ne',log_mul (by norm_num) hn.ne']
  ring

theorem threshold_eq (β : ℝ) : threshold β = score β slope := by
  rw [shift slope_bias β slope,threshold,← J_square,J_score tilt_slope]

lemma odds_mono (hq : Bias q) (hr : Bias r) (h : q < r) : oddsLog q < oddsLog r := by
  apply log_lt_log (div_pos hq.1 hq.compl.1)
  rw [div_lt_div_iff₀ hq.compl.1 hr.compl.1]
  linarith only [h]

lemma odds_nonneg (hq : Bias q) (hp : 1/2 ≤ q) : 0 ≤ oddsLog q := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hq.compl.1]
  linarith only [hp]

lemma improve (hq : Bias q) (hr : Bias r) (h : q < r) (hb : r ≤ β) :
    score β q < score β r := by
  rw [shift hq β r,shift hr β r]
  exact add_lt_add_of_lt_of_le (score_max hr hq h.ne) (mul_le_mul_of_nonneg_left
    (odds_mono hq hr h).le (sub_nonneg.mpr hb))

lemma bounded_bias (h : q ∈ Icc (1/2:ℝ) slope) : Bias q :=
  ⟨half_bias.1.trans_le h.1,h.2.trans_lt slope_bias.2⟩

theorem monotone_score (hb : slope ≤ β) :
    StrictMonoOn (fun q => score β q) (Icc (1/2:ℝ) slope) := by
  intro q hq r hr h
  exact improve (bounded_bias hq) (bounded_bias hr) h (hr.2.trans hb)

lemma peak (hq : Bias q) (hu : Bias u) : score u q ≤ score u u := by
  by_cases h : q = u
  · exact h ▸ le_rfl
  exact (score_max hu hq h).le

theorem support (hq : q ∈ Icc (1/2:ℝ) slope) (hu : u ≤ slope) :
    score u q ≤ upperCost u := by
  have ha := bounded_bias hq
  rw [upperCost]
  split_ifs with h
  · rw [shift ha u (1/2)]
    apply (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (odds_nonneg ha hq.1))).trans
    exact (peak ha half_bias).trans_eq (fair_score _)
  exact peak ha ⟨half_bias.1.trans_le (le_of_not_ge h),hu.trans_lt slope_bias.2⟩

lemma upper_eq (hq : 1/2 < q) : upperCost q = score q q :=
  ite_eq_right (not_le.mpr hq)

end

end Collatz.CriticalRate
