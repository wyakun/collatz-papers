module

public import Collatz.Fluctuations.Mass

/-!
# Absolute errors from pointwise convergence and a one-sided mass bound
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory

namespace Mesh

variable {c s : ℕ → ℝ} (m : Mesh c s) {a : ℕ → ℕ → ℝ}

include m

/-- Overlap with the lattice Gaussian exhausts all the mass. -/
lemma overlap
    (ha : ∀ t k, 0 ≤ a t k)
    (hl : ∀ x, Tendsto (fun t => hist (c t) (s t) (a t) x) atTop (𝓝 (phi x))) :
    Tendsto (fun t => ∑' k, min (a t k) (gaussian (c t) (s t) k)) atTop (𝓝 1) := by
  let b := fun t k => min (a t k) (gaussian (c t) (s t) k)
  have he : ∀ᶠ t in atTop, 1 ≤ s t := m.grows.eventually (eventually_ge_atTop 1)
  have hp (t : ℕ) (h : 1 ≤ s t) : 0 < s t := by linarith
  have hb (t : ℕ) (h : 1 ≤ s t) (k : ℕ) : 0 ≤ b t k :=
    le_min (ha t k) (gaussian_pos (hp t h) _ _).le
  have hm (t : ℕ) (h : 1 ≤ s t) (x : ℝ) : hist (c t) (s t) (b t) x =
      min (hist (c t) (s t) (a t) x) (hist (c t) (s t) (gaussian (c t) (s t)) x) := by
    unfold hist b
    split <;> simp [mul_min_of_nonneg _ _ (hp t h).le]
  have hh : Tendsto (fun t => ∫ x, hist (c t) (s t) (b t) x)
      atTop (𝓝 (∫ x, phi x)) := by
    refine tendsto_integral_filter_of_dominated_convergence envelope
      (Eventually.of_forall fun t => (hist_meas _ _ _).aestronglyMeasurable)
      ?_ envelope_int (ae_of_all _ fun x => ?_)
    · filter_upwards [he] with t h
      apply ae_of_all
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (hist_nn (hp t h) (hb t h) _ _),hm t h]
      have hu := hist_envelope h (c t) x
      rw [Real.norm_eq_abs] at hu
      exact (min_le_right _ _).trans ((le_abs_self _).trans hu)
    have hv := (hl x).min (m.value x)
    rw [min_self] at hv
    exact hv.congr' (he.mono fun t h => (hm t h x).symm)
  rw [phi_integral] at hh
  refine hh.congr' ?_
  filter_upwards [he] with t h
  exact hist_integral (hp t h) (Summable.of_nonneg_of_le (hb t h)
    (fun k => min_le_right _ _) (gaussian_sum h (c t))) _

theorem absolute
    (ha : ∀ t k, 0 ≤ a t k) (hs : ∀ t, Summable (a t))
    (hu : ∀ t, ∑' k, a t k ≤ 1)
    (hl : ∀ x, Tendsto (fun t => hist (c t) (s t) (a t) x) atTop (𝓝 (phi x))) :
    Tendsto (fun t => ∑' k, |a t k-gaussian (c t) (s t) k|) atTop (𝓝 0) := by
  have hh := (m.total.const_add 1).sub ((m.overlap ha hl).const_mul 2)
  norm_num at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun t => tsum_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [m.grows.eventually (eventually_ge_atTop 1)] with t ht
  let g := gaussian (c t) (s t)
  have hg : Summable g := gaussian_sum ht (c t)
  have hp : 0 < s t := by linarith
  have hm : Summable (fun k => min (a t k) (g k)) := Summable.of_nonneg_of_le
    (fun k => le_min (ha _ _) (gaussian_pos hp _ _).le) (fun _ => min_le_right _ _) hg
  have he (k : ℕ) : |a t k - g k| = a t k + g k - 2*min (a t k) (g k) := by
    rcases le_total (a t k) (g k) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change (∑' k, |a t k-g k|) ≤ 1+(∑' k, g k)-2*(∑' k, min (a t k) (g k))
  simp only [he]
  have hs' : Summable (fun k => a t k + g k) := (hs t).add hg
  rw [hs'.tsum_sub (hm.mul_left 2),(hs t).tsum_add hg,tsum_mul_left]
  exact sub_le_sub (add_le_add (hu t) le_rfl) le_rfl

end Mesh

end

end Collatz.Fluctuations
