module

public import Weights.Radii

/-! A Hausdorff covering criterion for a summable sequence of finite families. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

scoped instance two_measurable : MeasurableSpace Two := borel Two
scoped instance two_borel : BorelSpace Two := ⟨rfl⟩

theorem null_covers {ι : ℕ → Type} [∀ n, Fintype (ι n)] {E : Set Two}
    (g : ℝ≥0∞ → ℝ≥0∞) (f : ℕ → ℝ) (hf : Summable f)
    (T : (n : ℕ) → ι n → Set Two)
    (hr : ∀ᶠ n in atTop, ∀ i, ediam (T n i) ≤ sizeAt n)
    (hp : ∀ᶠ n in atTop, ∑ i, g (ediam (T n i)) ≤ ENNReal.ofReal (f n))
    (hc : ∀ x ∈ E, ∀ m : ℕ, ∃ n ≥ m, ∃ i, x ∈ T n i) :
    mkMetric g E = 0 := by
  let B (m : ℕ) (z : Σ j : ℕ, ι (j+m)) := T (z.1+m) z.2
  apply le_zero_iff.mp
  apply le_trans (mkMetric_le_liminf_tsum (ι := fun m => Σ j : ℕ, ι (j+m))
    E sizeAt sizeAt_limit B ?_ ?_ g)
  · rw [← (ENNReal.tendsto_sum_nat_add _ hf.tsum_ofReal_ne_top).liminf_eq]
    refine liminf_le_liminf ?_
    obtain ⟨M,hM⟩ := eventually_atTop.1 hp
    filter_upwards [eventually_ge_atTop M] with m hm
    rw [tsum_sigma (fun j i => g (ediam (T (j+m) i)))]
    apply tsum_le_tsum
    intro j
    simp only [tsum_fintype]
    exact hM _ (by omega)
  · obtain ⟨M,hM⟩ := eventually_atTop.1 hr
    filter_upwards [eventually_ge_atTop M] with m hm z
    exact (hM (z.1+m) (by omega) z.2).trans (sizeAt_anti (by omega))
  refine Eventually.of_forall fun m x hx => ?_
  obtain ⟨n,hn,i,hi⟩ := hc x hx m
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Set.mem_iUnion.mpr ⟨⟨j,i⟩,hi⟩

theorem null_patches {α : ℕ → Type} {E : Set Two}
    (g : ℝ≥0∞ → ℝ≥0∞) (f : ℕ → ℝ) (hf : Summable f)
    (s : (n : ℕ) → Finset (α n)) (k : (n : ℕ) → α n → ℕ)
    (w : (n : ℕ) → (a : α n) → Bits (k n a))
    (hr : ∀ᶠ n in atTop, ∀ i ∈ s n, n ≤ k n i)
    (hp : ∀ᶠ n in atTop, ∑ i ∈ s n, g (sizeAt (k n i)) ≤ ENNReal.ofReal (f n))
    (hc : ∀ x ∈ E, ∀ m : ℕ, ∃ n ≥ m, ∃ i ∈ s n, x ∈ patch (w n i)) :
    mkMetric g E = 0 := by
  apply null_covers (ι := fun n => ↥(s n)) g f hf (fun n i => patch (w n i))
  · filter_upwards [hr] with n hn i
    rw [patch_diameter]
    exact sizeAt_anti (hn _ i.property)
  · filter_upwards [hp] with n hn
    simp_rw [patch_diameter]
    rwa [sum_coe_sort (s n) (fun i => g (sizeAt (k n i)))]
  intro x hx m
  obtain ⟨n,hn,i,hi,ht⟩ := hc x hx m
  exact ⟨n,hn,⟨i,hi⟩,ht⟩

lemma power_cost {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    sizeAt n ^ s = ENNReal.ofReal (price s ^ n) := by
  rw [sizeAt,ENNReal.ofReal_rpow_of_nonneg (rad_pos n).le hs,rad,inv_pow,
    Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num),price_eq,
    Real.rpow_neg (by norm_num),inv_pow]

end
end Collatz.Weights
