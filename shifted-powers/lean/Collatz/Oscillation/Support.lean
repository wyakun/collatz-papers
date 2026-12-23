module

public import Collatz.Oscillation.Covers
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

open scoped BoundedContinuousFunction

def imageLaw (d : ℕ) := uniformLaw.map (curve d)

lemma image_prob (hd : 2 ≤ d) : IsProbabilityMeasure (imageLaw d) := by
  constructor
  rw [imageLaw,Measure.map_apply (curve_mono hd).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

def limitProb (hd : 2 ≤ d) : ProbabilityMeasure ℝ := ⟨imageLaw d,image_prob hd⟩

lemma image_full (hd : 2 ≤ d) : (limits d) ∈ ae (imageLaw d) := by
  change ∀ᵐ x ∂uniformLaw.map (curve d), x ∈ limits d
  apply (ae_map_iff (p := fun x => x ∈ limits d) (curve_mono hd).measurable.aemeasurable
    (limits_closed d).measurableSet).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,curve_zero]
    exact (limits_endpoints hd).1
  exact values_in hd ⟨x,⟨h,hx.2⟩,rfl⟩

theorem atomless (hd : 2 ≤ d) : NullSingletonClass (imageLaw d) := by
  constructor
  intro x
  rw [imageLaw,Measure.map_apply (curve_mono hd).measurable (measurableSet_singleton _),
    uniformLaw,Measure.restrict_apply' measurableSet_Ico]
  apply Set.Subsingleton.measure_zero
  intro y hy z hz
  exact (curve_strict hd).injOn (Set.Ico_subset_Icc_self hy.2) (Set.Ico_subset_Icc_self hz.2)
    ((show curve d y = x from hy.1).trans (show curve d z = x from hz.1).symm)

theorem singular (hd : 2 ≤ d) : (imageLaw d).MutuallySingular volume :=
  ⟨(limits d)ᶜ,(limits_closed d).measurableSet.compl,image_full hd,by
    rw [compl_compl,limits_null hd]⟩

theorem support_eq (hd : 2 ≤ d) : (imageLaw d).support = limits d := by
  refine Set.Subset.antisymm
    (Measure.support_subset_of_isClosed (limits_closed d) (image_full hd)) ?_
  rw [limits_eq hd]
  apply closure_minimal _ Measure.isClosed_support
  rintro _ ⟨v,hv,rfl⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨a,ha,h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp ((curve_left hd v) hU)
  apply lt_of_lt_of_le _ (Measure.le_map_apply (curve_mono hd).measurable.aemeasurable U)
  rw [uniformLaw,Measure.restrict_apply' measurableSet_Ico]
  have hm : Set.Ioo (max 0 a) v ⊆ (curve d ⁻¹' U) ∩ Set.Ico 0 1 := by
    intro y hy
    exact ⟨h ⟨(le_max_right _ _).trans_lt hy.1,hy.2.le⟩,
      (le_max_left _ _).trans hy.1.le,hy.2.trans hv.2⟩
  refine lt_of_lt_of_le ?_ (measure_mono hm)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hv.1 ha))

end

end Collatz.Oscillation
