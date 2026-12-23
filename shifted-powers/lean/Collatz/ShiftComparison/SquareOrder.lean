module

public import Collatz.ShiftComparison.Order

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)
open Fluctuations

noncomputable section

def endCoeff : ℝ := D₂ / (1-rho 2 slope)

lemma endCoeff_pos : 0 < endCoeff := div_pos D₂_pos geometric_square.compl.1

theorem end_model :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * endpoint 2 t) -
      endCoeff * total (rightWeight high t)) atTop (𝓝 0) := by
  apply endpoint_total.congr'
  filter_upwards with t
  rw [high_right, endCoeff, div_mul_div_comm]

def endScale (t : ℕ) := Real.sqrt t * time t

lemma end_floor :
    ∀ᶠ t in atTop, endCoeff * Z slope / 2 ≤ endScale t * endpoint 2 t := by
  have hb := half_pos (mul_pos endCoeff_pos tilt_slope.odds.1)
  filter_upwards [end_model.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hb))] with t ht
  change -(endCoeff * Z slope / 2) < Real.sqrt t * (time t * endpoint 2 t) -
    endCoeff * total (rightWeight high t) at ht
  have hl := mul_le_mul_of_nonneg_left (right_lower high t) endCoeff_pos.le
  rw [endScale, mul_assoc]
  linarith only [ht, hl]

theorem end_quotient {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun t : ℕ => Real.sqrt t * (time t * f t) -
      c * total (rightWeight high t)) atTop (𝓝 0)) :
    Tendsto (fun t => f t / endpoint 2 t) atTop (𝓝 (c / endCoeff)) := by
  apply quotient (half_pos (mul_pos endCoeff_pos tilt_slope.odds.1)) end_floor
  have hh := h.sub (end_model.const_mul (c / endCoeff))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards with t
  dsimp only [endScale]
  have := endCoeff_pos
  field_simp
  ring

def secondEndCoeff := D' 2 + D₂ * (rho 2 slope / (1-rho 2 slope))

theorem second_square_ratio :
    Tendsto (fun t => endTwo 2 t / endpoint 2 t) atTop (𝓝 (secondEndCoeff / endCoeff)) := by
  apply end_quotient
  simpa only [high_right,secondEndCoeff] using second_square

theorem second_square_order :
    SameOrder (endTwo 2) (fun t => exp (-(t:ℝ)*rate 2) / √(t:ℝ)) :=
  positive_transfer (div_pos (add_pos (D'_pos _) (mul_pos D₂_pos
    (div_pos geometric_square.1 geometric_square.compl.1))) endCoeff_pos)
    second_square_ratio square_endpoint

theorem second_square_conditional :
    SameOrder (fun t => surviveTwo 2 t / endTwo 2 t) (fun t => 1/(t:ℝ)) := by
  apply ((survival_order le_rfl).div second_square_order).congr
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : 0 < (t:ℝ) := by positivity
  have he := exp_pos (-(t:ℝ)*rate 2)
  field_simp

end

end Collatz.ShiftComparison
