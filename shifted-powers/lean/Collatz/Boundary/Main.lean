module

public import Collatz.Boundary.Series
public import Collatz.Boundary.Density

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

lemma radial_large (hd : 3 ≤ d) (j : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ w : ℂ, ‖w‖ < exp (rate d) ∧ dist w (point d j) < ε ∧ M < ‖generating d w‖ := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun r : ℝ => ‖1-(r:ℂ)‖ * M) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℂ))).sub
      ((Complex.continuous_ofReal.tendsto 1).comp ht)).norm.mul_const M
  have hp : Tendsto (fun r : ℝ => (r:ℂ) * point d j) (𝓝[<] 1) (𝓝 (point d j)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const (point d j)
  have hh := hl.eventually_lt (radial_limit hd j).norm
    (norm_pos_iff.mpr (transform_ne (by omega : 2 ≤ d) j))
  obtain ⟨r,hr,ha,hb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).and
    (((Metric.tendsto_nhds.mp hp) ε hε).and hh)).exists
  refine ⟨_,inside d j hr.1 hr.2,ha,?_⟩
  rw [norm_mul] at hb
  exact lt_of_mul_lt_mul_left hb (norm_nonneg _)

/-- The series is unbounded on the part of each neighbourhood of a boundary
point that lies inside the disc of convergence. -/
theorem unbounded (hd : 3 ≤ d) {z : ℂ} (hz : ‖z‖ = exp (rate d))
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ w : ℂ, ‖w‖ < exp (rate d) ∧ dist w z < ε ∧ M < ‖generating d w‖ := by
  obtain ⟨j,hj⟩ := dense_points d hz (half_pos hε)
  obtain ⟨w,hw,ha,hb⟩ := radial_large hd j (half_pos hε) M
  refine ⟨w,hw,(dist_triangle w (point d j) z).trans_lt ?_,hb⟩
  linarith

/-- No analytic germ at a point of the convergence circle can agree
with the survival series in the interior part of a neighbourhood. -/
theorem natural_boundary (hd : 3 ≤ d) {z : ℂ} (hz : ‖z‖ = exp (rate d)) :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, ‖w‖ < exp (rate d) → g w = generating d w := by
  rintro ⟨g,hg,he⟩
  have hb := hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖g z‖))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (he.and hb)
  obtain ⟨w,hw,ha,hl⟩ := unbounded hd hz hε (‖g z‖+1)
  obtain ⟨ha',hb'⟩ := hs (Metric.mem_ball.mpr ha)
  rw [← ha' hw] at hl
  exact (not_lt.mpr hl.le) hb'

end

end Collatz.Boundary
