module

public import Collatz.ShiftComparison.Higher

/-!
# Endpoint and survival ratios on the original block
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d : ℕ}

lemma quotient {f g s : ℕ → ℝ} {c b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ t in atTop, b ≤ s t * g t)
    (he : Tendsto (fun t => s t * f t - c * (s t * g t)) atTop (𝓝 0)) :
    Tendsto (fun t => f t / g t) atTop (𝓝 c) := by
  have hu : ∀ᶠ t in atTop, |(s t * g t)⁻¹| ≤ b⁻¹ := by
    filter_upwards [hl] with t ht
    rw [abs_of_pos (inv_pos.mpr (hb.trans_le ht))]
    simpa only [one_div] using one_div_le_one_div_of_le hb ht
  have hp := (mul_bounded he hu).add_const c
  rw [zero_add] at hp
  apply hp.congr'
  filter_upwards [hl] with t ht
  have hh := (hb.trans_le ht).ne'
  have hs := left_ne_zero_of_mul hh
  have hg := right_ne_zero_of_mul hh
  field_simp
  ring

theorem higher_ratio (hd : 3 ≤ d) :
    Tendsto (fun t => endTwo d t / endpoint d t) atTop (𝓝 (Z (qd d)^(d%2))) := by
  let b := coeff d * lower d / 2
  have hb : 0 < b := half_pos (mul_pos (coeff_pos hd) (lower_pos hd))
  apply quotient hb _ (higher_difference hd)
  filter_upwards [(scaled_probability hd high).eventually
    (Ioi_mem_nhds (neg_lt_zero.mpr hb)),eventually_gt_atTop 0] with t ht hp
  change -b < HigherProfile.rescale d t * probability d t (event high) - leading d high t at ht
  rw [endpoint_as (by omega : 2 ≤ d) hp]
  have hl := mul_le_mul_of_nonneg_left (right_min hd high t) (coeff_pos hd).le
  change b ≤ HigherProfile.rescale d t * probability d t (event high)
  unfold b at ht ⊢
  unfold leading at ht
  linarith only [ht,hl]

def survivorCoeff (d : ℕ) :=
  D' d * Collatz.Bridge.standard.flip.U ((zeros d:ℝ)*(1-slope))

lemma survivor_pos (d : ℕ) : 0 < survivorCoeff d := by
  have ha := initial_pos d
  rw [initial_height] at ha
  exact mul_pos (D'_pos d) (zero_lt_one.trans_le (Collatz.Bridge.Line.U_lower
    Collatz.Bridge.Line.regular_standard.flip ha))

def rateScale (t : ℕ) := Real.sqrt t ^ 3 * time t

lemma survival_floor :
    ∀ᶠ t in atTop, D₂ * A₂ * Z slope / 2 ≤ rateScale t * survival 2 t := by
  have hb := half_pos (mul_pos (mul_pos D₂_pos A₂_pos) tilt_slope.odds.1)
  filter_upwards [survival_total.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hb))] with t ht
  change -(D₂ * A₂ * Z slope / 2) < Real.sqrt t ^ 3 * (time t * survival 2 t) -
    D₂ * A₂ * total (rightWeight safe t) at ht
  have hl := mul_le_mul_of_nonneg_left (right_lower safe t) (mul_pos D₂_pos A₂_pos).le
  rw [rateScale,mul_assoc]
  linarith only [ht,hl]

theorem survival_ratio (hd : 2 ≤ d) :
    Tendsto (fun t => surviveTwo d t / survival 2 t)
      atTop (𝓝 (survivorCoeff d / (D₂ * A₂))) := by
  have hp := mul_pos D₂_pos A₂_pos
  apply quotient (half_pos (mul_pos hp tilt_slope.odds.1)) survival_floor
  have hh := (second_survival hd).sub
    (survival_total.const_mul (survivorCoeff d / (D₂ * A₂)))
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards with t
  dsimp only [rateScale,survivorCoeff]
  have := D₂_pos
  have := A₂_pos
  field_simp
  ring

end

end Collatz.ShiftComparison
