module

public import Collatz.Boundary.Transfer

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}


def fairCell (n h : ℕ) :=
  Z Rates.slope ^ h * (√(n:ℝ)^3 * standard.Q Rates.slope n (h+phase n) -
    density Rates.slope * standard.U (h+phase n))

lemma fairCell_limit (h : ℕ) : Tendsto (fun n => fairCell n h) atTop (𝓝 0) := by
  rw [show (0:ℝ) = Z Rates.slope ^ h * 0 by simp]
  apply Tendsto.const_mul
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Line.positive regular_standard (A := h+1) (by positivity) he] with t ht
  rw [Real.dist_eq,sub_zero]
  apply ht _ (add_le_add le_rfl (phase_lt t))
  exact ⟨h+bar t,by simp [standard,phase_form]; ring⟩

lemma fairCell_sum : Tendsto (fun n => ∑' h, fairCell n h) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := renewal_growth regular_standard
  have hs := major_sum.add ((geometric_quadratic tilt_slope.odds).mul_right
    (density Rates.slope*C))
  have hz := tilt_slope.odds.1
  have hc := density_pos slope_bias
  have hh : ∀ᶠ n in atTop, ∀ h, ‖fairCell n h‖ ≤
      major h + Z Rates.slope ^ h * poly h * (density Rates.slope*C) := by
    filter_upwards with n h
    rw [fairCell,mul_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hq := Q_nonneg regular_standard n (h+phase n)
      change 0 ≤ standard.Q Rates.slope n (h+phase n) at hq
      rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
      refine (mul_le_mul (root_le safe n) (Oscillation.weighted_bound n h)
        (by positivity) (by exact (pow_pos (rt_pos n) 3).le)).trans_eq ?_
      change rt n^3 * (major h * decay n) = _
      rw [decay,mul_left_comm,mul_one_div,div_self (by have := rt_pos n; positivity),mul_one]
    · have hu := zero_le_one.trans (U_lower regular_standard
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg h) (phase_pos n)))
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hb h _ (by linarith [phase_lt n,Nat.cast_nonneg (α := ℝ) h] :
          (h:ℝ)+phase n ≤ 2*h+1)) hc.le) (pow_pos hz _).le).trans_eq ?_
      ring
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g := fun _ => (0:ℝ)) hs fairCell_limit hh

lemma fair_scaled :
    Tendsto (fun n : ℕ => √(n:ℝ)^3 * (time n * positiveMass (1/2) n) -
      density Rates.slope * total (rightWeight safe n)) atTop (𝓝 0) := by
  have hz := tilt_slope.odds
  apply (mul_bounded (g := fun n => Z Rates.slope ^ phase n) fairCell_sum
    (Eventually.of_forall fun n => by
      rw [abs_of_pos (rpow_pos_of_pos hz.1 _)]
      exact rpow_le_one hz.1.le hz.2.le (phase_pos n).le)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hw := weighted_eq (d := 2) le_rfl n
  simp only [bias,ite_true] at hw
  rw [time,exp_nat_mul,mul_comm (exp _^n),← hw,massAt_Q tilt_slope hn,
    ← tsum_mul_right,← tsum_mul_right,← tsum_mul_left,total,← tsum_mul_left,
    ← Summable.tsum_sub (((weighted_sum n).mul_right _).mul_left _)
      ((right_sum safe n).mul_left _)]
  apply tsum_congr
  intro h
  simp only [fairCell,rightWeight,odds_power]
  ring

theorem fair_tracks :
    Tracks (positiveMass (1/2)) (density Rates.slope / (D₂*A₂)) := by
  have hp := mul_pos D₂_pos A₂_pos
  refine ⟨div_pos (density_pos slope_bias) hp,?_⟩
  apply ShiftComparison.quotient (half_pos (mul_pos hp tilt_slope.odds.1))
    ShiftComparison.survival_floor
  have hh := fair_scaled.sub (survival_total.const_mul (density Rates.slope / (D₂ * A₂)))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  dsimp only [ShiftComparison.rateScale,total,rightWeight]
  have := D₂_pos
  have := A₂_pos
  field_simp
  ring

theorem square_to_fair :
    Tendsto (fun n => survival 2 n / positiveMass (1/2) n)
      atTop (𝓝 (D₂ * A₂ / density Rates.slope)) := by
  simpa only [inv_div] using fair_tracks.2.inv₀ fair_tracks.1.ne'

end

end Collatz.Boundary
