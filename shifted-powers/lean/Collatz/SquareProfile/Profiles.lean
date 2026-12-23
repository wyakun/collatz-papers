module

public import Collatz.SquareProfile.Dominated

/-!
# Convergence in the sum of absolute cell errors
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

theorem error_sum (c : Condition) (t : ℕ) : Summable (error c t) :=
  ((observed_sum c t).sub (prediction_sum c t)).abs

theorem joint_limit (c : Condition) :
    Tendsto (fun t => ∑' z, error c t z) atTop (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := domination c
  have hu : ∀ᶠ t : ℕ in atTop, ∀ z, ‖error c t z‖ ≤ g z := by
    filter_upwards [eventually_ge_atTop 24] with t ht z
    rw [Real.norm_eq_abs,error,abs_abs]
    exact h t ht z
  have hn (z) : Tendsto (fun t => error c t z) atTop (𝓝 0) := by
    simpa only [error,abs_zero] using (cell_limit c z).abs
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g := fun _ => 0) hg hn hu

def D₂ := density slope * cost 2 slope

lemma D₂_pos : 0 < D₂ := mul_pos (density_pos slope_bias) (cost_pos tilt_slope 2)

lemma odds_power (t h : ℕ) :
    Z slope ^ ((h:ℝ) + phase t) = Z slope ^ h * Z slope ^ phase t := by
  rw [Real.rpow_add tilt_slope.odds.1,Real.rpow_natCast]

lemma high_prediction (t k h : ℕ) :
    prediction high t (k,h) = D₂ * rho 2 slope ^ k * Z slope ^ ((h:ℝ) + phase t) := by
  dsimp [prediction,profile,factor,D₂]
  rw [odds_power]
  ring

lemma safe_prediction (t k h : ℕ) :
    prediction safe t (k,h) = D₂ * rho 2 slope ^ k * standard.flip.U (launch 2 k) *
      Z slope ^ ((h:ℝ) + phase t) * standard.U (h + phase t) := by
  dsimp [prediction,profile,factor,D₂]
  rw [odds_power,finish_phase]
  ring

theorem high_profile :
    Tendsto (fun t : ℕ => ∑' z : ℕ × ℕ,
      |Real.sqrt t * (time t * joint (t := t) High z.1 z.2) -
      D₂ * rho 2 slope ^ z.1 * Z slope ^ ((z.2:ℝ) + phase t)|) atTop (𝓝 0) := by
  apply (joint_limit high).congr'
  apply Eventually.of_forall
  intro t
  apply tsum_congr
  rintro ⟨k,h⟩
  simp only [error,observed,power,pow_one,array,event,high_prediction]

theorem safe_profile :
    Tendsto (fun t : ℕ => ∑' z : ℕ × ℕ,
      |Real.sqrt t ^ 3 * (time t * joint (t := t) Safe z.1 z.2) -
      D₂ * rho 2 slope ^ z.1 * standard.flip.U (launch 2 z.1) *
        Z slope ^ ((z.2:ℝ) + phase t) * standard.U (z.2 + phase t)|) atTop (𝓝 0) := by
  apply (joint_limit safe).congr'
  apply Eventually.of_forall
  intro t
  apply tsum_congr
  rintro ⟨k,h⟩
  simp only [error,observed,power,array,event,safe_prediction]

theorem total_limit (c : Condition) :
    Tendsto (fun t => (∑' z, observed c t z) - ∑' z, prediction c t z) atTop (𝓝 0) := by
  apply small_of_abs (joint_limit c)
  apply Eventually.of_forall
  intro t
  rw [← (observed_sum c t).tsum_sub (prediction_sum c t)]
  simpa only [Real.norm_eq_abs,error] using
    norm_tsum_le_tsum_norm ((observed_sum c t).sub (prediction_sum c t)).norm

end

end Collatz.SquareProfile
