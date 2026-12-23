module

public import Collatz.HigherProfile.Fixed

/-!
# Joint convergence for higher degrees in the sum of absolute differences
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

variable {d : ℕ}

theorem sum_columns (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => ∑' h, column d c t h) atTop (𝓝 0) := by
  have hz := (tilt_qd hd).odds
  have hs := (summable_geometric_of_lt_one hz.1.le hz.2).mul_left (cap d)
  have hu : ∀ᶠ t in atTop, ∀ h, ‖column d c t h‖ ≤ cap d * Z (qd d)^h := by
    filter_upwards [remains (zeros d),grid_active hd,
      (grid_limit hd).eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 2))] with t ht hg hv h
    rw [Real.norm_eq_abs,abs_of_nonneg (column_nn _ _ _ _)]
    exact column_cap hd c ht hg (le_of_lt hv) h
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g := fun _ => 0) hs (column_limit hd c) hu

theorem kept_limit (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (working d c t) (model d c t)) atTop (𝓝 0) := by
  apply (sum_columns hd c).congr'
  filter_upwards [grid_active hd] with t ht
  let f := fun z => |working d c t z - model d c t z|
  have h : Summable f := ((working_sum d c t).sub (model_sum hd c ht)).abs
  exact second_mass h

theorem joint (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (actual d c t) (model d c t)) atTop (𝓝 0) := by
  have h := (omitted_gap hd c).add (kept_limit hd c)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => gap_nonneg _ _) ?_
  filter_upwards [grid_active hd] with t ht
  exact gap_triangle (actual_sum _ _ _) (working_sum _ _ _) (model_sum hd _ ht)

theorem total_error (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => total (actual d c t) - total (model d c t)) atTop (𝓝 0) := by
  apply Collatz.Bridge.small_of_abs (joint hd c)
  filter_upwards [grid_active hd] with t ht
  exact mass_gap (actual_sum d c t) (model_sum hd c ht)

end

end Collatz.HigherProfile
