module

public import Collatz.Boundary.Fourier

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

lemma phase_approx {v ε : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (he : 0 < ε) :
    ∃ j : ℕ, dist (phase j) v < ε := by
  obtain ⟨i,hi,hj⟩ := tau_dense hv (min_le_right (v+ε) 1) (lt_min (by linarith) hv')
  change v < phase (i+1) at hi
  refine ⟨i+1,?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hi)]
  exact sub_lt_iff_lt_add'.mpr (lt_min_iff.mp hj).1

lemma polar_phase (z : ℂ) : ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ (‖z‖:ℂ) * character 1 v = z := by
  let y := -z.arg / (2*π)
  refine ⟨Int.fract y,Int.fract_nonneg _,Int.fract_lt_one _,?_⟩
  have he : freq 1 * ((Int.fract y : ℝ) : ℂ) =
      (z.arg:ℂ)*Complex.I + (⌊y⌋:ℂ)*(2*π*Complex.I) := by
    have h : freq 1 * (y:ℂ) = (z.arg:ℂ)*Complex.I := by
      unfold y freq
      push_cast
      have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      field_simp
    rw [← h,show Int.fract y = y - ⌊y⌋ from rfl]
    unfold freq
    push_cast
    ring
  rw [character,he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,
    mul_one,Complex.norm_mul_exp_arg_mul_I]

theorem dense_points (d : ℕ) {z : ℂ} (hz : ‖z‖ = exp (rate d))
    {ε : ℝ} (he : 0 < ε) : ∃ j : ℕ, dist (point d j) z < ε := by
  obtain ⟨v,hv,hv',heq⟩ := polar_phase z
  rw [hz] at heq
  have hc := (continuous_const (y := (exp (rate d) : ℂ))).mul (continuous_character 1)
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := v)) ε he
  obtain ⟨j,hj⟩ := phase_approx hv hv' hδ
  refine ⟨j,?_⟩
  rw [point,direction_phase,← heq]
  exact ht hj

end

end Collatz.Boundary
