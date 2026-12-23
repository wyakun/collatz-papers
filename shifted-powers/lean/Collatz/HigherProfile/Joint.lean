module

public import Collatz.HigherProfile.Columns

/-!
# Removing the error in the Gaussian normalizing sum
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d : ℕ}

def leading (d : ℕ) (c : Condition) (t : ℕ) :=
  coeff d * total (right d c t)

theorem leading_limit (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => total (model d c t) - leading d c t) atTop (𝓝 0) := by
  have hh := (((grid_limit hd).sub_const 1).abs.const_mul (coeff d)).mul_const
    (1-Z (qd d))⁻¹
  rw [sub_self,abs_zero,mul_zero,zero_mul] at hh
  apply small_of_abs hh
  filter_upwards [grid_active hd] with t ht
  have h₀ : 0 ≤ total (right d c t) := tsum_nonneg fun _ => (right_range hd c t _).1
  rw [model_total hd c ht,leading,← sub_mul,
    show coeff d * total (massGrid (qd d) d t) - coeff d =
      coeff d * (total (massGrid (qd d) d t)-1) by ring,
    abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_pos (coeff_pos hd)]
  exact mul_le_mul_of_nonneg_left (right_upper hd c t)
    (mul_nonneg (coeff_pos hd).le (abs_nonneg _))

theorem scaled_probability (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => rescale d t * probability d t (event c) - leading d c t)
      atTop (𝓝 0) := by
  have hh := (total_error hd c).add (leading_limit hd c)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [actual_total d c ht]
  ring

theorem leading_high (hd : 3 ≤ d) (t : ℕ) :
    leading d high t = coeff d * cyclic (qd d) t / (1-Z (qd d)) := by
  have hz := (tilt_qd hd).odds
  simp only [leading,total,right,Reversal.restriction,mul_one,tsum_mul_right,
    tsum_geometric_of_lt_one hz.1.le hz.2,div_eq_mul_inv]
  ring

theorem leading_safe (hd : 3 ≤ d) (t : ℕ) :
    leading d safe t = coeff d *
      ∑' h : ℕ, Z (qd d)^((h:ℝ)+phase t) * Reversal.psi (qd d) ((h:ℝ)+phase t) := by
  simp only [leading,total,right_eq hd,Reversal.restriction,finish_phase]

end

end Collatz.HigherProfile
