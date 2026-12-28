module
public import Crossings.Arithmetic.FixedForms
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Completing independent forms by coordinate projections. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External Set Submodule


variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype I] [Fintype J]

/-- Complete a family in the span using only input vectors. The last
inequality keeps track of the lower bound for the added coordinates. -/
theorem complete_family (z : I → V) (hz : LinearIndependent F z) (y : J → V)
    (hy : LinearIndependent F y) (hs : ∀ j, y j ∈ span F (range z))
    (w : V → ℝ) (C : ℝ) (low : ∀ i, -C ≤ w (z i)) :
    ∃ b : I → V, LinearIndependent F b ∧ (∀ i, b i ∈ span F (range z)) ∧
      (∑ j, w (y j)) + Fintype.card J * C ≤ (∑ i, w (b i)) + Fintype.card I * C := by
  classical
  obtain ⟨t,ht,sy,g,u⟩ := exists_linearIndepOn_id_extension hy.linearIndepOn_id
    (subset_union_left (s := range y) (t := range z))
  have st : t ⊆ span F (range z) := by
    rintro a ha
    rcases ht ha with ⟨j,rfl⟩|h
    · exact hs j
    · exact subset_span h
  have eq : span F t = span F (range z) :=
    le_antisymm (span_le.mpr st) (span_le.mpr (subset_union_right.trans g))
  let _ := (((finite_range y).union (finite_range z)).subset ht).fintype
  have ce : Fintype.card I = Fintype.card t := by
    rw [← finrank_span_eq_card hz,← eq,finrank_span_set_eq_card u,Set.toFinset_card]
  let e := Fintype.equivOfCardEq ce
  refine ⟨fun i => (e i).val,u.comp e e.injective,fun i => st (e i).property,?_⟩
  have ry : (Finset.univ.image y) ⊆ t.toFinset := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Set.mem_toFinset.mpr (sy (mem_range_self _))
  have ineq := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => w a + C) ry (by
    intro a ha n
    rcases ht (Set.mem_toFinset.mp ha) with ⟨j,rfl⟩|⟨i,rfl⟩
    · exact (n (Finset.mem_image_of_mem y (Finset.mem_univ _))).elim
    · exact neg_le_iff_add_nonneg.mp (low i))
  have right : ∑ a ∈ t.toFinset, (w a + C) = ∑ i, (w (e i).val + C) := by
    rw [e.sum_comp (fun j => w j.val + C)]
    exact Finset.sum_subtype t.toFinset (fun a => Set.mem_toFinset) (fun a => w a + C)
  rw [Finset.sum_image hy.injective.injOn,right] at ineq
  simpa [Finset.sum_add_distrib] using ineq

namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)

theorem get_forms (z b : I → s.L)
    (h : LinearIndependent ℚ b) (g : ∀ i, b i ∈ span ℚ (range z)) :
    ∃ a : I → I → ℚ, LinearIndependent ℚ a ∧ ∀ i, s.form z (a i) = b i := by
  choose a ha using fun i => (mem_span_range_iff_exists_fun ℚ).mp (g i)
  refine ⟨a,LinearIndependent.of_comp (Fintype.linearCombination ℚ z) ?_,ha⟩
  rwa [show ⇑(Fintype.linearCombination ℚ z) ∘ a = b from funext ha]

theorem fixed_incomplete_fin {d : ℕ} [Nonempty (Fin d)]
    (input : Schlickewei) (S : Finset Place) (hi : none ∈ S)
    (z : Fin d → s.L) (hz : LinearIndependent ℚ z)
    (y : Place → J → s.L)
    (hy : ∀ v ∈ S, LinearIndependent ℚ (y v))
    (hs : ∀ v ∈ S, ∀ j, y v j ∈ span ℚ (range z))
    (C : ℝ) (low : ∀ v ∈ S, ∀ i, -C ≤ s.w v (z i)) :
    (∑ v ∈ S, ∑ j, s.w v (y v j)) + S.card * (Fintype.card J * C) ≤
      d * s.A S z + S.card * (d * C) := by
  classical
  have ex (v : Place) (hv : v ∈ S) : ∃ a : Fin d → Fin d → ℚ,
      LinearIndependent ℚ a ∧
        (∑ j, s.w v (y v j)) + Fintype.card J * C ≤
          (∑ i, s.w v (s.form z (a i))) + d * C := by
    obtain ⟨b,hb,sb,g⟩ := complete_family z hz (y v) (hy v hv) (hs v hv) (s.w v) C (low v hv)
    obtain ⟨a,ha,ea⟩ := s.get_forms z b hb sb
    exact ⟨a,ha,by simpa only [ea,Fintype.card_fin] using g⟩
  choose! L hL gL using ex
  have a := s.fixed input S hi z hz L hL
  have b := Finset.sum_le_sum gL
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at b
  exact b.trans (add_le_add a le_rfl)


theorem fixed_incomplete [Nonempty I]
    (input : Schlickewei) (S : Finset Place) (hi : none ∈ S)
    (z : I → s.L) (hz : LinearIndependent ℚ z)
    (y : Place → J → s.L)
    (hy : ∀ v ∈ S, LinearIndependent ℚ (y v))
    (hs : ∀ v ∈ S, ∀ j, y v j ∈ span ℚ (range z))
    (C : ℝ) (low : ∀ v ∈ S, ∀ i, -C ≤ s.w v (z i)) :
    (∑ v ∈ S, ∑ j, s.w v (y v j)) + S.card * (Fintype.card J * C) ≤
      Fintype.card I * s.A S z + S.card * (Fintype.card I * C) := by
  let e := (Fintype.equivFin I).symm
  let _ : Nonempty (Fin (Fintype.card I)) := e.surjective.nonempty
  have a : ∀ v ∈ S, ∀ j, y v j ∈ span ℚ (range (z ∘ e)) := by
    rw [e.surjective.range_comp]
    exact hs
  exact (s.fixed_incomplete_fin input S hi _ (hz.comp e e.injective) y hy a C
      (fun v h i => low v h (e i))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (s.A_comp S z e) (by positivity)) le_rfl)

end Scale

end Crossings.Arithmetic
