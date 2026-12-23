module

public import Collatz.Fluctuations.Projection

/-!
# Probability mass and bounded continuous tests
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory

namespace Mesh

variable {c s : ℕ → ℝ} (m : Mesh c s)

include m

/-- Weak convergence of the lattice approximation using the defining
bounded continuous tests. -/
theorem test {f : ℝ → ℝ} {A : ℝ} (hf : Continuous f) (hA : ∀ x, |f x| ≤ A) :
    Tendsto (fun t => ∑' k, gaussian (c t) (s t) k * f (node (c t) (s t) k))
      atTop (𝓝 (∫ x, phi x * f x)) := by
  let H := fun (t : ℕ) (x : ℝ) =>
    hist (c t) (s t) (gaussian (c t) (s t)) x * f (node (c t) (s t) (readout (c t) (s t) x))
  let a := fun (t k : ℕ) => gaussian (c t) (s t) k * f (node (c t) (s t) k)
  have he (t : ℕ) : H t = hist (c t) (s t) (a t) := by
    funext x
    unfold H hist a
    split <;> simp [mul_assoc]
  have ht : ∀ᶠ t in atTop, 1 ≤ s t := m.grows.eventually (eventually_ge_atTop 1)
  have hp : Tendsto (fun t => ∫ x, H t x) atTop (𝓝 (∫ x, phi x * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => envelope x * A)
      (Eventually.of_forall fun t => ?_) ?_ (envelope_int.mul_const _) (ae_of_all _ fun x => ?_)
    · rw [he]
      exact (hist_meas _ _ _).aestronglyMeasurable
    · filter_upwards [ht] with t h
      apply ae_of_all
      intro x
      unfold H
      rw [norm_mul,Real.norm_eq_abs (f _)]
      exact mul_le_mul (hist_envelope h _ _) (hA _) (abs_nonneg _) (envelope_nn _)
    exact (m.value x).mul ((hf.tendsto _).comp (m.point x))
  refine hp.congr' ?_
  filter_upwards [ht] with t h
  have hs : 0 < s t := by linarith
  rw [he]
  apply hist_integral hs
  refine Summable.of_norm_bounded ((gaussian_sum h (c t)).mul_right A) (fun k => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (gaussian_pos hs _ _)]
  exact mul_le_mul_of_nonneg_left (hA _) (gaussian_pos hs _ _).le

theorem total :
    Tendsto (fun t => ∑' k, gaussian (c t) (s t) k) atTop (𝓝 1) := by
  simpa only [mul_one,phi_integral] using
    m.test (f := fun _ => 1) continuous_const (A := 1) (fun _ => by norm_num)

end Mesh

end

end Collatz.Fluctuations
