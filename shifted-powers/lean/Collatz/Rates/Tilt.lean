module

public import Collatz.Rates.Slope

/-!
# Tilting a Bernoulli law

The shell factor is geometric for squares and constant at the tilt
chosen for higher degrees.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q : ℝ} {d t : ℕ}

def Tilt (q : ℝ) := 1/2 < q ∧ q < 1

lemma Tilt.bias (h : Tilt q) : Bias q := ⟨by linarith [h.1],h.2⟩

lemma tilt_slope : Tilt slope := ⟨by linarith [slope_bounds.1],slope_bias.2⟩

lemma tilt_qd (hd : 3 ≤ d) : Tilt (qd d) :=
  ⟨qd_half (by omega), (qd_lt_slope hd).trans slope_bias.2⟩

noncomputable def B (q : ℝ) := 1 / (2*(1-q))

/-- Inverse odds. -/
noncomputable def Z (q : ℝ) := (1-q)/q

noncomputable def rho (d : ℕ) (q : ℝ) := (2*q)^d / 2

noncomputable def scale (q : ℝ) (t : ℕ) := B q ^ t * Z q ^ bar t

lemma Tilt.base (hq : Tilt q) : 1 < B q := by
  rw [B,one_lt_div (mul_pos (by norm_num) hq.bias.compl.1)]
  linarith [hq.1]

lemma Tilt.odds (hq : Tilt q) : Bias (Z q) :=
  ⟨div_pos hq.bias.compl.1 hq.bias.1, (div_lt_one hq.bias.1).mpr (by linarith [hq.1])⟩

lemma Tilt.twice (hq : Tilt q) : 1 < 2*q := by linarith [hq.1]

lemma Tilt.bpos (hq : Tilt q) : 0 < B q := zero_lt_one.trans hq.base

lemma Tilt.rpos (hq : Tilt q) (d : ℕ) : 0 < rho d q :=
  div_pos (pow_pos (zero_lt_one.trans hq.twice) _) (by norm_num)

lemma scale_pos (hq : Tilt q) (t : ℕ) : 0 < scale q t :=
  mul_pos (pow_pos hq.bpos _) (pow_pos hq.odds.1 _)

theorem geometric_square : Bias (rho 2 slope) := by
  refine ⟨tilt_slope.rpos 2, ?_⟩
  unfold rho
  nlinarith [slope_bias.1,slope_bounds.2]

theorem flat_higher (hd : 3 ≤ d) : rho d (qd d) = 1 := by
  rw [rho,qd_equation (by omega)]
  norm_num

open Real

noncomputable def J (q : ℝ) := -log (B q) - slope * log (Z q)

noncomputable def score (u q : ℝ) :=
  u * log (2*q) + (1-u) * log (2*(1-q))

noncomputable def rate (d : ℕ) :=
  if d = 2 then score slope slope
  else log 2 / d - (1-slope) * log (qd d / (1-qd d))

lemma J_score (hq : Tilt q) : J q = score slope q := by
  have h1 := hq.bias.1
  have h2 := hq.bias.compl.1
  unfold J score B Z
  rw [log_div one_ne_zero (by positivity),log_one,log_div h2.ne' h1.ne',
    log_mul (by norm_num) h1.ne',log_mul (by norm_num) h2.ne']
  ring

theorem J_square : J slope = rate 2 := by
  rw [J_score tilt_slope,rate,ite_eq_left rfl]

theorem J_higher (hd : 3 ≤ d) : J (qd d) = rate d := by
  have h := (tilt_qd hd).bias
  have h2 := h.compl.1
  have h1 := h.1
  have he : log (2*qd d) = log 2/d := by
    rw [twice_qd,log_rpow (by norm_num)]
    ring
  rw [J_score (tilt_qd hd),rate,ite_eq_right (by omega : d ≠ 2),← he,score,
    log_div h1.ne' h2.ne',log_mul (by norm_num) h1.ne',log_mul (by norm_num) h2.ne']
  ring

lemma scale_bounds (hq : Tilt q) (t : ℕ) :
    Z q * exp (-(t:ℝ)*J q) ≤ scale q t ∧ scale q t ≤ exp (-(t:ℝ)*J q) := by
  have hz := hq.odds.1
  have hn := log_neg hz hq.odds.2
  have hb := hq.bpos
  have he : scale q t = exp ((t:ℝ)*log (B q) + (bar t:ℝ)*log (Z q)) := by
    rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log hb,exp_log hz]
    rfl
  rw [he,show Z q * exp (-(t:ℝ)*J q) =
    exp (log (Z q) + -(t:ℝ)*J q) by rw [exp_add,exp_log hz],exp_le_exp,exp_le_exp,J]
  constructor
  · linarith only [mul_le_mul_of_nonpos_right (bar_le t) hn.le]
  linarith only [mul_le_mul_of_nonpos_right (bar_gt t).le hn.le]

private lemma strict_log_term {u q : ℝ} (hu : 0 < u) (hq : 0 < q) (hn : q ≠ u) :
    u * log (2*q) - u * log (2*u) < q-u := by
  have hx := log_lt_sub_one_of_pos (div_pos hq hu)
    (show q/u ≠ 1 by rwa [Ne,div_eq_iff hu.ne',one_mul])
  rw [log_div hq.ne' hu.ne'] at hx
  have h := mul_lt_mul_of_pos_left hx hu
  rw [mul_sub u (q/u),mul_div_cancel₀ _ hu.ne'] at h
  rw [log_mul (by norm_num) hq.ne',log_mul (by norm_num) hu.ne']
  linarith only [h]

lemma score_max {u : ℝ} (hu : Bias u) (hq : Bias q) (hn : q ≠ u) :
    score u q < score u u := by
  have h1 := strict_log_term hu.1 hq.1 hn
  have h2 := strict_log_term hu.compl.1 hq.compl.1 (by simpa using hn)
  unfold score
  linarith only [h1,h2]

lemma J_pos (hq : Tilt q) (hs : q ≤ slope) : 0 < J q := by
  have h1 := score_max hq.bias (show Bias (1/2) by unfold Bias; norm_num) hq.1.ne
  have h0 : score q (1/2) = 0 := by norm_num [score]
  rw [h0] at h1
  have hp := hq.bias.1
  have hn := hq.bias.compl.1
  have he : log (2*(1-q)) < log (2*q) :=
    log_lt_log (by positivity) (by linarith [hq.1])
  rw [J_score hq]
  unfold score at h1 ⊢
  linarith only [h1,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr he.le)]

theorem gap (hd : 3 ≤ d) : 0 < rate d ∧ rate d < rate 2 := by
  rw [← J_higher hd,← J_square]
  refine ⟨J_pos (tilt_qd hd) (qd_lt_slope hd).le, ?_⟩
  rw [J_score (tilt_qd hd),J_score tilt_slope]
  exact score_max slope_bias (tilt_qd hd).bias (qd_lt_slope hd).ne

theorem rate_pos (hd : 2 ≤ d) : 0 < rate d := by
  rcases hd.eq_or_lt with h|h
  · rw [← h,← J_square]
    exact J_pos tilt_slope le_rfl
  exact (gap h).1

end Collatz.Rates
