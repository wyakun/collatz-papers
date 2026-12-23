module

public import Collatz.ShiftComparison.Square

/-!
# The excess shift in higher degree
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

open Fluctuations

variable {d : ℕ}

lemma odd_bounded (hd : 0 < d) :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, |Real.sqrt t * (time t * oddMass high d t)| ≤ C := by
  have hz := tilt_slope.odds
  have hb := hz.compl.1
  refine ⟨1 + D' d / (1-Z slope),?_⟩
  filter_upwards [(odd_endpoint hd).eventually (Iio_mem_nhds zero_lt_one)] with t ht
  change Real.sqrt t * (time t * oddMass high d t) -
      D' d * (Z slope ^ phase t / (1-Z slope)) < 1 at ht
  have h : D' d * (Z slope ^ phase t / (1-Z slope)) ≤ D' d / (1-Z slope) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (D'_pos d).le
      (phase_bounds t).2) hb.le
  have h0 : 0 ≤ time t * oddMass high d t := by unfold time oddMass; positivity
  rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
  linarith only [ht,h]

lemma odd_negligible (hd : 3 ≤ d) :
    Tendsto (fun t => HigherProfile.rescale d t * oddMass high d t) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := odd_bounded (by omega : 0 < d)
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (rate d-rate 2)).le
    (exp_lt_one_iff.mpr (sub_neg.mpr (Rates.gap hd).2))
  have hr := he.mul (sqrt_grows.const_div_atTop 1)
  rw [zero_mul] at hr
  apply (mul_bounded hr hC).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  dsimp only [HigherProfile.rescale,time]
  rw [← exp_nat_mul,mul_sub,exp_sub]
  field_simp

theorem even_higher (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun t => HigherProfile.rescale d t * region j (raw d high t) -
      Z (qd d)^j * (HigherProfile.rescale d t * endpoint d t)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t => region j (actual d high t) - region j (model d high t))
      atTop (𝓝 0) := by
    apply small_of_abs (HigherProfile.joint hd high)
    filter_upwards [grid_active hd] with t ht
    exact regional_gap (actual_sum _ _ _) (model_sum hd _ ht) j
  have hz := ((total_error hd high).add (model_zero hd)).const_mul (Z (qd d)^j)
  rw [add_zero,mul_zero] at hz
  have hr := hh.sub hz
  rw [sub_zero] at hr
  apply hr.congr'
  filter_upwards [grid_active hd,eventually_gt_atTop 0] with t ht hp
  rw [higher_region hd ht j,actual_total _ _ hp,endpoint_as (by omega : 2 ≤ d) hp]
  change region j (fun z => HigherProfile.rescale d t * raw d high t z) - _ - _ = _
  rw [scaled_region]
  simp only [event]
  ring

theorem higher_difference (hd : 3 ≤ d) :
    Tendsto (fun t => HigherProfile.rescale d t * endTwo d t -
      Z (qd d)^(d%2) * (HigherProfile.rescale d t * endpoint d t)) atTop (𝓝 0) := by
  have h := (odd_negligible hd).add (even_higher hd (d%2))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [remains (zeros d+1)] with t ht
  rw [exact_endpoint (by omega : 2 ≤ d) (by omega : bar t+zeros d+1 ≤ t)]
  ring

end

end Collatz.ShiftComparison
