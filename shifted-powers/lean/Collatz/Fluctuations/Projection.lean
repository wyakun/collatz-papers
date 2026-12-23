module

public import Collatz.Fluctuations.Integrals

/-!
# Grid evaluation of the normal density
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory

def gaussian (c s : ℝ) (k : ℕ) := phi (node c s k) / s

variable {s c x : ℝ}

theorem gaussian_pos (hs : 0 < s) (c : ℝ) (k : ℕ) :
    0 < gaussian c s k := div_pos (phi_pos _) hs

theorem readout_bounds (hs : 0 < s) (h : 0 ≤ c+s*x) :
    |node c s (readout c s x)-x| ≤ 1/s := by
  obtain ⟨hh,hu⟩ := (node_bounds hs (readout c s x)).mpr ⟨h,rfl⟩
  have he (k : ℕ) : node c s (k+1) = node c s k + 1/s := by
    simp only [node,Nat.cast_add,Nat.cast_one]
    ring
  rw [he] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith

lemma hist_gauss (hs : 0 < s) (h : 0 ≤ c+s*x) :
    hist c s (gaussian c s) x = phi (node c s (readout c s x)) := by
  simp only [hist,h,ite_true,gaussian,mul_div_cancel₀ _ hs.ne']

theorem hist_envelope (hs : 1 ≤ s) (c x : ℝ) :
    ‖hist c s (gaussian c s) x‖ ≤ envelope x := by
  have hp : 0 < s := by linarith
  by_cases hh : 0 ≤ c+s*x
  · rw [hist_gauss hp hh,Real.norm_eq_abs,abs_of_pos (phi_pos _)]
    exact phi_close ((readout_bounds hp hh).trans (one_div_le_one_div_of_le zero_lt_one hs |>.trans_eq
      (by norm_num)))
  simp [hist,hh,envelope_nn]

theorem gaussian_sum (hs : 1 ≤ s) (c : ℝ) : Summable (gaussian c s) := by
  have hp : 0 < s := by linarith
  apply hist_summable hp (fun _ => (gaussian_pos hp _ _).le) (c := c)
  exact envelope_int.mono' (hist_meas _ _ _).aestronglyMeasurable (ae_of_all _ (hist_envelope hs c))

/-- The center is many mesh widths from the left edge at every fixed
standardized coordinate, and the mesh shrinks. -/
structure Mesh (c s : ℕ → ℝ) : Prop where
  grows : Tendsto s atTop atTop
  interior : ∀ x : ℝ, ∀ᶠ t in atTop, 0 ≤ c t + s t * x

namespace Mesh

variable {c s : ℕ → ℝ} (m : Mesh c s)
include m

theorem point (x : ℝ) :
    Tendsto (fun t => node (c t) (s t) (readout (c t) (s t) x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (m.grows.const_div_atTop 1) (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [m.grows.eventually (eventually_gt_atTop 0),m.interior x] with t ht hh
  rw [Real.dist_eq]
  exact readout_bounds ht hh

theorem value (x : ℝ) :
    Tendsto (fun t => hist (c t) (s t) (gaussian (c t) (s t)) x) atTop (𝓝 (phi x)) := by
  refine ((phi_continuous.tendsto x).comp (m.point x)).congr' ?_
  filter_upwards [m.grows.eventually (eventually_gt_atTop 0),m.interior x] with t ht hh
  exact (hist_gauss ht hh).symm

end Mesh

end

end Collatz.Fluctuations
