module
public import Crossings.Geometry.Cover
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Discarding the time classes of positive Lebesgue measure. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


variable {T : ℝ} {C : ℝ → ℝ → Prop}

def timeClass (T : ℝ) (C : ℝ → ℝ → Prop) (t : ℝ) : Set ℝ :=
  {u ∈ Icc 0 T | C t u}

def discarded (T : ℝ) (C : ℝ → ℝ → Prop) : Set ℝ :=
  {t ∈ Icc 0 T | volume (timeClass T C t) ≠ 0}

def times (T : ℝ) (C : ℝ → ℝ → Prop) : Set ℝ :=
  Ioo 0 T \ discarded T C

structure TimeClasses (T : ℝ) (C : ℝ → ℝ → Prop) : Prop where
  equiv : Equivalence C
  meas : ∀ t ∈ Icc 0 T, MeasurableSet (timeClass T C t)

namespace TimeClasses
variable (H : TimeClasses T C)
include H

theorem class_eq {t u : ℝ} (h : C t u) : timeClass T C t = timeClass T C u := by
  ext v
  exact ⟨fun k => ⟨k.1,H.equiv.trans (H.equiv.symm h) k.2⟩,
    fun k => ⟨k.1,H.equiv.trans h k.2⟩⟩

theorem class_rel {t l r : ℝ} (hl : l ∈ timeClass T C t) (hr : r ∈ timeClass T C t) :
    C l r := H.equiv.trans (H.equiv.symm hl.2) hr.2

theorem discarded_cover :
    ∃ D : ℕ → Set ℝ, discarded T C = ⋃ n, D n ∧ (∀ n, MeasurableSet (D n)) ∧
      ∀ n, ∀ l ∈ D n, ∀ r ∈ D n, C l r := by
  let F := timeClass T C '' discarded T C
  have meas : ∀ i : F, MeasurableSet (i : Set ℝ) := by
    rintro ⟨_,t,ht,rfl⟩
    exact H.meas t ht.1
  have dis : Pairwise (Disjoint on (fun i : F => (i : Set ℝ))) := by
    rintro ⟨_,t,ht,rfl⟩ ⟨_,u,hu,rfl⟩ ne
    apply disjoint_left.mpr
    intro x h k
    exact ne (Subtype.ext (H.class_eq (H.equiv.trans h.2 (H.equiv.symm k.2))))
  have cnt : F.Countable := by
    have f := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) meas dis
    apply (f.image (fun i : F => (i : Set ℝ))).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨⟨_,t,ht,rfl⟩,pos_of_ne_zero ht.2,rfl⟩
  rcases F.eq_empty_or_nonempty with h|h
  · have e : discarded T C = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have m : timeClass T C t ∈ F := ⟨t,ht,rfl⟩
      rw [h] at m
      exact m
    exact ⟨fun _ => ∅,by simp [e],fun _ => MeasurableSet.empty,by simp⟩
  obtain ⟨D,hD⟩ := cnt.exists_eq_range h
  have m : ∀ n, D n ∈ F := fun n => hD.symm ▸ mem_range_self n
  refine ⟨D,?_,fun n => meas ⟨_,m n⟩,?_⟩
  · ext x
    constructor
    · intro hx
      have k : timeClass T C x ∈ F := ⟨x,hx,rfl⟩
      rw [hD] at k
      obtain ⟨n,hn⟩ := k
      exact mem_iUnion.mpr ⟨n,hn.symm ▸ (show x ∈ timeClass T C x from ⟨hx.1,H.equiv.refl x⟩)⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨t,ht,e⟩ := m n
      rw [← e] at hn
      exact ⟨hn.1,by rw [← H.class_eq hn.2]; exact ht.2⟩
  · intro n
    obtain ⟨t,_,e⟩ := m n
    rw [← e]
    exact fun _ hl _ hr => H.class_rel hl hr

theorem discarded_measurable : MeasurableSet (discarded T C) := by
  obtain ⟨D,hD,hm,_⟩ := H.discarded_cover
  rw [hD]
  exact MeasurableSet.iUnion hm

theorem times_measurable : MeasurableSet (times T C) :=
  measurableSet_Ioo.diff H.discarded_measurable

end TimeClasses

theorem time_class_null {D : Set ℝ} (rel : ∀ l ∈ D, ∀ r ∈ D, C l r) :
    volume (D ∩ times T C) = 0 := by
  rcases (D ∩ times T C).eq_empty_or_nonempty with eq|ne
  · rw [eq,measure_empty]
  obtain ⟨x,hx⟩ := ne
  have sub : D ∩ times T C ⊆ timeClass T C x :=
    fun y hy => ⟨Ioo_subset_Icc_self hy.2.1,rel x hx.1 y hy.1⟩
  apply measure_mono_null sub
  by_contra hn
  exact hx.2.2 ⟨Ioo_subset_Icc_self hx.2.1,hn⟩

theorem time_cover_null {E : Set ℝ} (cov : ClassCover C E) : volume (E ∩ times T C) = 0 := by
  obtain ⟨D,s,_,rel⟩ := cov
  apply measure_mono_null (inter_subset_inter_left (times T C) s)
  rw [iUnion_inter]
  exact measure_iUnion_null (fun n => time_class_null (rel n))

theorem times_subset (T : ℝ) (C : ℝ → ℝ → Prop) : times T C ⊆ Ioo 0 T := sdiff_subset

end Crossings.Geometry
