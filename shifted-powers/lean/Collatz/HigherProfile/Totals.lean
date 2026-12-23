module

public import Collatz.HigherProfile.Joint

/-!
# The four higher-degree formulas on the original input block
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d t : ℕ}

/-- Joint endpoint profile on all pairs (valuation, excess). -/
theorem joint_high (hd : 3 ≤ d) :
    Tendsto (fun t => ∑' z : ℕ × ℕ, |rescale d t * raw d high t z -
      coeff d * massGrid (qd d) d t z.1 * Z (qd d)^((z.2:ℝ)+phase t)|)
      atTop (𝓝 0) := by
  apply (joint hd high).congr'
  filter_upwards with t
  simp only [gap,actual,model,tensor,right_eq hd,Reversal.restriction,mul_one,mul_assoc]

/-- Joint survival profile, with strict avoidance at the moving excess. -/
theorem joint_safe (hd : 3 ≤ d) :
    Tendsto (fun t => ∑' z : ℕ × ℕ, |rescale d t * raw d safe t z -
      coeff d * massGrid (qd d) d t z.1 * Z (qd d)^((z.2:ℝ)+phase t) *
        Reversal.psi (qd d) ((z.2:ℝ)+phase t)|) atTop (𝓝 0) := by
  apply (joint hd safe).congr'
  filter_upwards with t
  simp only [gap,actual,model,tensor,right_eq hd,Reversal.restriction,finish_phase,mul_assoc]

theorem endpoint_profile (hd : 3 ≤ d) :
    Tendsto (fun t => rescale d t * endpoint d t -
      coeff d * Z (qd d)^phase t / (1-Z (qd d))) atTop (𝓝 0) := by
  apply (scaled_probability hd high).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [endpoint_as (by omega : 2 ≤ d) ht,leading_high hd]
  rfl

theorem survival_profile (hd : 3 ≤ d) :
    Tendsto (fun t => rescale d t * survival d t -
      coeff d * ∑' h : ℕ, Z (qd d)^((h:ℝ)+phase t) * Reversal.psi (qd d) ((h:ℝ)+phase t))
      atTop (𝓝 0) := by
  apply (scaled_probability hd safe).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [survival_as (by omega : 2 ≤ d) ht,leading_safe hd]
  rfl

end

end Collatz.HigherProfile
