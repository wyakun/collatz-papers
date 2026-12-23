module

public import Collatz.Fluctuations.Limit

/-!
# Arbitrary moving cutoffs on the standardized grid
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory Classical

namespace Mesh

variable {c s : ℕ → ℝ} (m : Mesh c s)

include m

theorem vanishing (P : ℕ → ℕ → Prop) [∀ t k, Decidable (P t k)]
    (h : ∀ x, ∀ᶠ t in atTop, ¬ P t (readout (c t) (s t) x)) :
    Tendsto (fun t => ∑' k, if P t k then gaussian (c t) (s t) k else 0)
      atTop (𝓝 0) := by
  let a := fun t k => if P t k then gaussian (c t) (s t) k else 0
  have hh (t : ℕ) (x : ℝ) : hist (c t) (s t) (a t) x =
      if P t (readout (c t) (s t) x) then hist (c t) (s t) (gaussian (c t) (s t)) x else 0 := by
    unfold hist a
    split_ifs <;> simp
  have he : ∀ᶠ t in atTop, 1 ≤ s t := m.grows.eventually (eventually_ge_atTop 1)
  have ht : Tendsto (fun t => ∫ x, hist (c t) (s t) (a t) x)
      atTop (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence envelope
      (Eventually.of_forall fun _ => (hist_meas _ _ _).aestronglyMeasurable)
      ?_ envelope_int (ae_of_all _ fun x => ?_)
    · filter_upwards [he] with t ht
      apply ae_of_all
      intro x
      rw [hh]
      split
      · exact hist_envelope ht _ _
      rw [norm_zero]
      exact envelope_nn x
    refine tendsto_const_nhds.congr' ((h x).mono fun t ht => ?_)
    exact ((hh t x).trans (ite_eq_right ht)).symm
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [he] with t ht
  have hp : 0 < s t := by linarith
  apply hist_integral hp
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (gaussian_sum ht (c t))
  all_goals
    have h₀ := (gaussian_pos hp (c t) k).le
    simp only [a]
    split <;> simp [h₀]

theorem tail {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => ∑' k, if r t < |node (c t) (s t) k| then
      gaussian (c t) (s t) k else 0) atTop (𝓝 0) := by
  refine m.vanishing _ (fun x => ?_)
  filter_upwards [((m.point x).abs).eventually (Iio_mem_nhds (lt_add_one |x|)),
    hr.eventually (eventually_ge_atTop (|x|+1))] with t ht ht'
  exact not_lt.mpr ((le_of_lt ht).trans ht')

end Mesh

end

end Collatz.Fluctuations
