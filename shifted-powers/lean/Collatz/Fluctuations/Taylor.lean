module

public import Collatz.Bridge.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A quadratic remainder at zero
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

def remainder (x : ℝ) :=
  if x = 0 then (1:ℝ)/2 else (x-log (1+x))/x^2

lemma remainder_eq (x : ℝ) : x^2 * remainder x = x-log (1+x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [remainder,ite_eq_right hx,mul_div_cancel₀ _ (by positivity)]

lemma remainder_bound {x : ℝ} (hx : |x| < 1) :
    |remainder x - 1/2| ≤ |x|/(1-|x|) := by
  by_cases hz : x = 0
  · norm_num [hz,remainder]
  have ht := Real.abs_log_sub_add_sum_range_le (by rwa [abs_neg] : |-x| < 1) 2
  norm_num [sum_range_succ] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < x^2)
  rw [← abs_of_nonneg (sq_nonneg x),← abs_mul,mul_sub,remainder_eq]
  rw [abs_of_nonneg (sq_nonneg x)]
  convert ht using 1
  · rw [← abs_neg]
    congr 1
    ring
  rw [← sq_abs]
  ring

lemma remainder_limit : Tendsto remainder (𝓝 0) (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun x : ℝ => |x|/(1-|x|)) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0:ℝ))).abs
    simpa using! h.div (h.const_sub 1) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
  exact remainder_bound hx

def curvature (x : ℝ) := (1+x)*remainder x-1

lemma curvature_limit : Tendsto curvature (𝓝 0) (𝓝 (-(1:ℝ)/2)) := by
  have h : Tendsto (fun x : ℝ => 1+x) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_add 1
  convert (h.mul remainder_limit).sub_const 1 using 2 <;> norm_num [curvature]

lemma curvature_eq (x : ℝ) :
    x-(1+x)*log (1+x) = x^2 * curvature x := by
  unfold curvature
  calc
    _ = (1+x)*(x-log (1+x))-x^2 := by ring
    _ = _ := by rw [← remainder_eq]; ring

end

end Collatz.Fluctuations
