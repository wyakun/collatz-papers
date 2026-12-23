module

public import Collatz.Rates.SquareLower
public import Collatz.Rates.SquareUpper
public import Collatz.Rates.HigherUpper
public import Collatz.Rates.Padded
public import Collatz.Rates.Order

/-!
# First-descent orders for shifted powers

These theorems use the actual trajectories on the dyadic parameter
block. No external probability or number-theoretic input is assumed.
-/

@[expose] public section

namespace Collatz.Rates

open Filter Powers

variable {d : ℕ}

open Real

/-- Conditional survival given an endpoint above the start. -/
noncomputable def conditional (d t : ℕ) := survival d t / endpoint d t

theorem conditional_counts (hd : 2 ≤ d) {t : ℕ} (ht : 0 < t) :
    0 < endpointCount d t ∧
    conditional d t = (survivalCount d t:ℝ) / endpointCount d t := conditional_ratio hd ht

theorem square_survival :
    SameOrder (survival 2) (fun t => exp (-(t:ℝ)*rate 2) / ((t:ℝ)*√(t:ℝ))) := by
  have hv := varBit_pos slope_bias
  have h := order_scaled (p := 3) (f := survival 2) tilt_slope sqLower_pos
    (sqUpper_pos (show 0 < 288 / varBit slope^3 by positivity))
    (ready_eventually.mono fun _ ht => ⟨square_survival_lower ht,square_survival_upper ht.1⟩)
  apply h.congr
  filter_upwards with t
  rw [J_square,pow_succ,sq_sqrt (by positivity)]

theorem square_endpoint :
    SameOrder (endpoint 2) (fun t => exp (-(t:ℝ)*rate 2) / √(t:ℝ)) := by
  have hv := varBit_pos slope_bias
  have h := order_scaled (p := 1) (f := endpoint 2) tilt_slope sqLower_pos
    (sqUpper_pos (show 0 < 1 / varBit slope by positivity)) (by
      filter_upwards [ready_eventually] with t ht
      rw [pow_one]
      exact ⟨square_endpoint_lower ht,square_endpoint_upper ht.1⟩)
  simpa only [J_square,pow_one] using h

theorem square_conditional :
    SameOrder (conditional 2) (fun t => 1/(t:ℝ)) := by
  apply (square_survival.div square_endpoint).congr
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : 0 < (t:ℝ) := by positivity
  have he := exp_pos (-(t:ℝ)*rate 2)
  field_simp

private theorem higher_orders (hd : 3 ≤ d) (f : ℕ → ℝ)
    (h : ∀ t, 0 < t → survival d t ≤ f t ∧ f t ≤ endpoint d t) :
    SameOrder f (fun t => exp (-(t:ℝ)*rate d)) := by
  have hq := tilt_qd hd
  have hs := order_scaled (p := 0) (f := f) hq (hiLower_pos hd) (hiUpper_pos hq d) (by
    filter_upwards [windows_eventually hq (qd_lt_slope hd) d,eventually_ge_atTop 1] with t hw ht
    obtain ⟨N,hw⟩ := hw
    rw [pow_zero,mul_one]
    have hh := h t ht
    exact ⟨(higher_survival_lower hd hw).trans hh.1,
      hh.2.trans (higher_endpoint_upper hd hw.fit)⟩)
  simpa only [J_higher hd,pow_zero,div_one] using hs

theorem higher_survival (hd : 3 ≤ d) :
    SameOrder (survival d) (fun t => exp (-(t:ℝ)*rate d)) :=
  higher_orders hd _ fun _ ht => ⟨le_rfl,(probability_bounds (by omega : 2 ≤ d) ht).2.1⟩

theorem higher_endpoint (hd : 3 ≤ d) :
    SameOrder (endpoint d) (fun t => exp (-(t:ℝ)*rate d)) :=
  higher_orders hd _ fun _ ht => ⟨(probability_bounds (by omega : 2 ≤ d) ht).2.1,le_rfl⟩

theorem higher_conditional (hd : 3 ≤ d) :
    SameOrder (conditional d) (fun _ => 1) := by
  apply ((higher_survival hd).div (higher_endpoint hd)).congr
  filter_upwards with t
  exact div_self (exp_pos _).ne'

theorem entropy_gap (hd : 3 ≤ d) :
    rate 2 - rate d =
      slope * log (slope / qd d) + (1-slope) * log ((1-slope)/(1-qd d)) := by
  have hs := slope_bias.1
  have ht := slope_bias.compl.1
  have hq := (tilt_qd hd).bias.1
  have hp := (tilt_qd hd).bias.compl.1
  rw [← J_square,← J_higher hd,J_score tilt_slope,J_score (tilt_qd hd),score,score,
    log_div hs.ne' hq.ne',log_div ht.ne' hp.ne',
    log_mul (by norm_num) hs.ne',log_mul (by norm_num) ht.ne',
    log_mul (by norm_num) hq.ne',log_mul (by norm_num) hp.ne']
  ring

end Collatz.Rates
