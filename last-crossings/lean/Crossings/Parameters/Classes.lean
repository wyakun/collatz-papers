module
public import Crossings.Parameters.Fibers
public import Crossings.Gap.Uniform

/-! Countably many base-field classes for the exceptional intercepts. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


theorem cover_classes (input : Schlickewei) {E : Set ℝ} (h : E ⊆ Icc 0 W.T)
    (count : (timeClass W.T W.BClass '' E).Countable) : ClassCover W.BClass E := by
  let e := W.time_classes input
  rcases E.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ => ∅,empty_subset _,fun _ => MeasurableSet.empty,by simp⟩
  obtain ⟨D,hD⟩ := count.exists_eq_range (ne.image _)
  have mem (n : ℕ) : ∃ t ∈ Icc 0 W.T, timeClass W.T W.BClass t = D n := by
    obtain ⟨t,ht,eq⟩ := show D n ∈ timeClass W.T W.BClass '' E from
      hD.symm ▸ mem_range_self n
    exact ⟨_,h ht,eq⟩
  refine ⟨D,?_,?_,?_⟩
  · intro t ht
    have m := mem_image_of_mem (timeClass W.T W.BClass) ht
    rw [hD] at m
    obtain ⟨n,hn⟩ := m
    exact mem_iUnion.mpr ⟨n,hn.symm ▸ (show t ∈ timeClass W.T W.BClass t from
      ⟨h ht,e.equiv.refl t⟩)⟩
  · intro n
    obtain ⟨t,ht,eq⟩ := mem n
    exact eq ▸ e.meas t ht
  · intro n
    obtain ⟨t,_,eq⟩ := mem n
    rw [← eq]
    exact fun _ a _ b => e.class_rel a b

theorem exceptional_slopes {b : Set (A U)} (hb : b.Countable) :
    {t ∈ Icc 0 W.T | IsAlgebraic (enlarge (tiny W.scale) b) (W.horizontal t)}.Countable := by
  obtain ⟨D,k,_,h⟩ := W.horizontal_tight.exceptional (tiny_tame W.scale) hb
  apply k.mono
  rintro t ⟨ht,ha⟩
  obtain ⟨u,hu,rfl⟩ := h t ht ha
  exact hu

variable (input : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)

include input np in
theorem split_classes (t : ℝ) :
    (timeClass W.T W.BClass '' timeClass W.T W.algClass t).Countable := by
  let q := fun a : W.Fiber t => timeClass W.T W.BClass a.val
  have eq : timeClass W.T W.BClass '' timeClass W.T W.algClass t = range q := by
    ext z
    exact ⟨fun ⟨u,hu,e⟩ => ⟨⟨u,hu⟩,e⟩,fun ⟨a,e⟩ => ⟨_,a.property,e⟩⟩
  rw [eq]
  apply (W.scale.data input).countable_classes np W.diff W.slopeUnit W.diff_alg
    W.slopeUnit_mem W.diff_int W.diff_w W.diff_e q
  intro a b m
  apply Eq.symm
  apply (W.time_classes input).class_eq
  rwa [diff,diff,sub_sub_sub_cancel_left] at m

include input np in
theorem exceptional_intercepts {b : Set (A U)} (hb : b.Countable) :
    (timeClass W.T W.BClass '' {t ∈ Icc 0 W.T |
      IsAlgebraic (enlarge (wideC W.scale) b) (W.vertical t)}).Countable := by
  obtain ⟨D,k,_,h⟩ := (W.vertical_tight input).exceptional (wide_tame W.scale) hb
  apply (k.biUnion fun u _ => W.split_classes input np u).mono
  rintro _ ⟨t,⟨ht,ha⟩,rfl⟩
  obtain ⟨u,hu,c⟩ := h t ht ha
  exact mem_biUnion hu ⟨t,⟨ht,c⟩,rfl⟩

end Crossings.Geometry.Window
