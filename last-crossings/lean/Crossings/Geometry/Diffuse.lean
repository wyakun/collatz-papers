module
public import Crossings.Geometry.Events
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! Diffuse witnesses on uncountable Borel sets and positive compact pieces. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


variable {μ : Measure ℝ} {A E : Set ℝ}

theorem singleton_null_of_atomless (μ : Measure ℝ) [NoAtoms μ] : NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_contra h
  exact NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.mpr (pos_of_ne_zero h))

theorem supported_outside (pos : 0 < μ A) (hm : MeasurableSet A) (null : μ E = 0) :
    ∃ x ∈ A, x ∈ (μ.restrict A).support ∧ x ∉ E := by
  let ν := μ.restrict A
  have nz : ν ≠ 0 := by
    exact fun h => pos.ne' (Measure.restrict_eq_zero.mp h)
  let : NeZero ν := ⟨nz⟩
  have a : ∀ᵐ x ∂ν, x ∈ A := ae_restrict_mem hm
  have b : ∀ᵐ x ∂ν, x ∈ ν.support := ν.support_mem_ae
  have c : ∀ᵐ x ∂ν, x ∉ E := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact measure_mono_null (subset_refl E) (le_zero_iff.mp
      (((Measure.restrict_le_self : ν ≤ μ) E).trans_eq null))
  exact (a.and (b.and c)).exists

theorem supported_pair [NullSingletonClass μ] (pos : 0 < μ A) (hm : MeasurableSet A) :
    ∃ x ∈ A, ∃ y ∈ A, x ∈ (μ.restrict A).support ∧ y ∈ (μ.restrict A).support ∧ x ≠ y := by
  obtain ⟨x,hx,sx,_⟩ := supported_outside pos hm (measure_empty : μ ∅ = 0)
  obtain ⟨y,hy,sy,h⟩ := supported_outside pos hm (measure_singleton x)
  exact ⟨x,hx,y,hy,sx,sy,fun e => h e.symm⟩

/-- On the real line the finite diffuse measures used below have no
measurable atoms in the full sense. -/
theorem atomless_of_singleton_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    NoAtoms μ := by
  refine ⟨fun A h => ?_⟩
  obtain ⟨x,_,y,_,sx,sy,hxy⟩ := supported_pair h.pos h.measurableSet
  obtain ⟨V,D,hV,hD,xV,yD,dis⟩ := t2_separation hxy
  have l := ((μ.restrict A).mem_support_iff_forall _).mp sx V (hV.mem_nhds xV)
  have r := ((μ.restrict A).mem_support_iff_forall _).mp sy D (hD.mem_nhds yD)
  rw [Measure.restrict_apply hV.measurableSet] at l
  rw [Measure.restrict_apply hD.measurableSet] at r
  have e := (h.measure_eq_zero_or_eq (inter_subset_right (s := V))).resolve_left l.ne'
  have d : Disjoint (V ∩ A) (D ∩ A) := dis.mono inter_subset_left inter_subset_left
  have m : μ (V ∩ A ∪ D ∩ A) ≤ μ A := measure_mono (union_subset inter_subset_right inter_subset_right)
  rw [measure_union d (hD.measurableSet.inter h.measurableSet),e] at m
  exact (not_lt.mpr m) (ENNReal.lt_add_right (measure_ne_top μ A) r.ne')

/-- A direct Borel isomorphism transfers the uniform distribution
on the unit interval. The measure is concentrated on A. -/
theorem supported_probability (hm : MeasurableSet A) (large : ¬ A.Countable) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ NoAtoms μ ∧ μ A = 1 := by
  let : StandardBorelSpace A := hm.standardBorel
  have hA : ¬ Countable A := by rwa [countable_coe_iff]
  have real_large : ¬ Countable ℝ := by
    intro h
    have m := (to_countable (Icc (0:ℝ) 1)).measure_zero volume
    simp [Real.volume_Icc] at m
  let e : ℝ ≃ᵐ A := PolishSpace.measurableEquivOfNotCountable real_large hA
  let f : ℝ → ℝ := fun x => e x
  have mf : Measurable f := measurable_subtype_coe.comp e.measurable
  have inj : Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let μ := ν.map f
  have prob : ν univ = 1 := by simp [ν,Real.volume_Icc]
  have p : IsProbabilityMeasure μ := ⟨by simp only [μ,Measure.map_apply mf MeasurableSet.univ,
    preimage_univ,prob]⟩
  have n : NullSingletonClass μ := by
    refine ⟨fun x => ?_⟩
    rw [show μ = ν.map f from rfl,Measure.map_apply mf (measurableSet_singleton _)]
    apply Set.Subsingleton.measure_zero
    exact fun _ hx _ hy => inj (hx.trans hy.symm)
  refine ⟨μ,p,n,atomless_of_singleton_null μ,?_⟩
  rw [show μ = ν.map f from rfl,Measure.map_apply mf hm,
    show f ⁻¹' A = univ from eq_univ_iff_forall.mpr (fun x => (e x).property),prob]

structure Cell (μ : Measure ℝ) (A : Set ℝ) where
  carrier : Set ℝ
  compact : IsCompact carrier
  inside : carrier ⊆ A
  mass : 0 < μ carrier

namespace Cell

theorem exists_of_positive [μ.InnerRegularCompactLTTop] (hm : MeasurableSet A) (fin : μ A ≠ ⊤) (pos : 0 < μ A) :
    Nonempty (Cell μ A) := by
  obtain ⟨K,hK,cK,bK⟩ := hm.exists_isCompact_sdiff_lt fin pos.ne'
  refine ⟨K,cK,hK,pos_of_ne_zero ?_⟩
  intro z
  rw [measure_sdiff_null z] at bK
  exact lt_irrefl _ bK

instance : LE (Cell μ A) where
  le K L := K.carrier ⊆ L.carrier

instance : Preorder (Cell μ A) where
  le_refl _ := fun _ h => h
  le_trans _ _ _ h m := fun _ t => m (h t)

theorem nonempty (K : Cell μ A) : K.carrier.Nonempty :=
  nonempty_of_measure_ne_zero K.mass.ne'

def Core (K : Cell μ A) (x : ℝ) : Prop :=
  x ∈ K.carrier ∧ x ∈ (μ.restrict K.carrier).support

theorem exists_core (K : Cell μ A) (null : μ E = 0) :
    ∃ x, K.Core x ∧ x ∉ E := by
  obtain ⟨x,hx,sx,n⟩ := supported_outside K.mass K.compact.measurableSet null
  exact ⟨x,⟨hx,sx⟩,n⟩

def part (K : Cell μ A) {x : ℝ} (h : K.Core x) {r : ℝ} (p : 0 < r) : Cell μ A where
  carrier := Metric.closedBall x r ∩ K.carrier
  compact := (isCompact_closedBall x r).inter K.compact
  inside := inter_subset_right.trans K.inside
  mass := by
    rw [← Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    exact ((μ.restrict K.carrier).mem_support_iff_forall _).mp h.2 _ (Metric.closedBall_mem_nhds _ p)

theorem part_le (K : Cell μ A) {x : ℝ} (h : K.Core x) {r : ℝ} (p : 0 < r) :
    K.part h p ≤ K := inter_subset_right

theorem part_diam (K : Cell μ A) {x : ℝ} (h : K.Core x) {r : ℝ} (p : 0 < r) :
    Metric.ediam (K.part h p).carrier ≤ ENNReal.ofReal (2*r) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro u hu v hv
  have hu' : dist u x ≤ r := Metric.mem_closedBall.mp hu.1
  have hv' : dist v x ≤ r := Metric.mem_closedBall.mp hv.1
  linarith [dist_triangle_right u v x]

theorem split [NullSingletonClass μ] (K : Cell μ A) {r : ℝ} (p : 0 < r) :
    ∃ V : Bool → Cell μ A, (∀ b, V b ≤ K) ∧
      (∀ b, Metric.ediam (V b).carrier ≤ ENNReal.ofReal r) ∧
      Disjoint (V false).carrier (V true).carrier := by
  obtain ⟨x,hx,y,hy,sx,sy,hxy⟩ := supported_pair K.mass K.compact.measurableSet
  let ε := min (r/2) (dist x y / 3)
  have he : 0 < ε := lt_min (half_pos p) (div_pos (dist_pos.mpr hxy) (by norm_num))
  have h₁ : 2*ε ≤ r := by linarith [show ε ≤ r/2 from min_le_left _ _]
  have h₂ : 2*ε < dist x y := by linarith [show ε ≤ dist x y / 3 from min_le_right _ _]
  let X := K.part ⟨hx,sx⟩ he
  let Y := K.part ⟨hy,sy⟩ he
  refine ⟨fun b => if b then Y else X,?_,?_,?_⟩
  · intro b
    cases b <;> exact inter_subset_right
  · intro b
    cases b
    · exact (K.part_diam ⟨hx,sx⟩ he).trans (ENNReal.ofReal_le_ofReal h₁)
    · exact (K.part_diam ⟨hy,sy⟩ he).trans (ENNReal.ofReal_le_ofReal h₁)
  · apply disjoint_left.mpr
    intro u hu hv
    have hu' : dist u x ≤ ε := Metric.mem_closedBall.mp hu.1
    have hv' : dist u y ≤ ε := Metric.mem_closedBall.mp hv.1
    linarith [dist_triangle_left x y u]

end Cell

end Crossings.Geometry
