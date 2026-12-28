module
public import Crossings.Gap.Recovery
public import Crossings.Gap.Local

/-! The uniform gap of Lemma 3.2 and countability of the classes
in §4.2. The only external theorem required here is Newton–Puiseux. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open IntermediateField Filter TopologicalSpace
open scoped Topology
variable [CharZero K] (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  Crossings.External.NewtonPuiseux k)

include np in
theorem generator_gap (E : IntermediateField D.B L) [FiniteDimensional D.B E] :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ E, z ∈ D.O → D.e z⁻¹ < η →
      IntermediateField.adjoin D.B ({z}:Set L) = E → z ∈ D.B := by
  by_contra! h
  have hs : D.Short E := by
    intro ε hε
    obtain ⟨z,hz,ho,he,eq,_⟩ := h ε hε
    exact ⟨z,hz,ho,he,eq⟩
  obtain ⟨z,hz,_,_,_,hn⟩ := h 1 one_pos
  rw [D.short_eq_bot np hs,IntermediateField.mem_bot] at hz
  obtain ⟨c,rfl⟩ := hz
  exact hn c.property

include np in
/-- Uniform over all generators of all intermediate fields of E. -/
theorem gap (E : IntermediateField D.B L) [FiniteDimensional D.B E] :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ E, z ∈ D.O → D.e z⁻¹ < η → z ∈ D.B := by
  classical
  let J := IntermediateField D.B E
  have fin : Finite J := Field.finite_intermediateField_of_exists_primitive_element D.B E
    (Field.exists_primitive_element D.B E)
  let _ : Fintype J := Fintype.ofFinite _
  have fd (U : J) : FiniteDimensional D.B (IntermediateField.lift (F := E) U) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (IntermediateField.lift_le (F := E) U)).toLinearMap
      (IntermediateField.inclusion (IntermediateField.lift_le (F := E) U)).injective
  choose η hη bound using fun U : J => D.generator_gap np (IntermediateField.lift (F := E) U)
  obtain ⟨U,_,hU⟩ := Finset.univ.exists_min_image η ⟨⊥,Finset.mem_univ _⟩
  refine ⟨η U,hη U,?_⟩
  intro z hz ho he
  let T : J := IntermediateField.adjoin D.B ({⟨z,hz⟩}:Set E)
  have eq : (IntermediateField.lift (F := E) T) = IntermediateField.adjoin D.B ({z}:Set L) :=
    IntermediateField.lift_adjoin_simple D.B E ⟨z,hz⟩
  refine bound T z ?_ ho (he.trans_le (hU _ (Finset.mem_univ _))) eq.symm
  rw [eq]
  exact mem_adjoin_simple_self _ _

include np in
/-- Countability on a parameter space of points in one algebraic class.
The quotient q need only be constant on B-classes. -/
theorem countable_classes {T : Type} [TopologicalSpace T] [SecondCountableTopology T]
    (r : T → L) (u : T → Lˣ) (hr : ∀ t, IsAlgebraic D.B (r t)) (hu : ∀ t, u t ∈ D.G)
    (ho : ∀ t, ∀ᶠ s in 𝓝 t, (r t - r s)/(u t : L) ∈ D.O)
    (hw : ∀ t v, Tendsto (fun s => D.w v ((r t - r s)/(u t : L))) (𝓝 t) (𝓝 0))
    (he : ∀ t, Tendsto (fun s => D.e (((r t - r s)/(u t : L))⁻¹)) (𝓝 t) (𝓝 0))
    {U : Type*} (q : T → U)
    (hq : ∀ t s, r t - r s ∈ D.B → q s = q t) :
    (range q).Countable := by
  apply D.field_strata r u hr hu ho hw q
  intro t
  let F := IntermediateField.adjoin D.B ({r t}:Set L)
  let _ : FiniteDimensional D.B F := IntermediateField.adjoin.finiteDimensional (hr t).isIntegral
  obtain ⟨η,hη,bound⟩ := D.gap np F
  filter_upwards [ho t,(he t).eventually_lt_const hη] with s hs hse
  intro eq
  have mem : r s ∈ F := by
    unfold F
    rw [eq]
    exact mem_adjoin_simple_self _ _
  have unit := D.unit_mem (hu t)
  have hb := bound _ (F.div_mem (F.sub_mem (mem_adjoin_simple_self D.B (r t)) mem)
    (D.mem_B_mem_extension unit)) hs hse
  apply hq
  have h := D.B.mul_mem hb unit
  rwa [div_mul_cancel₀ _ (u t).ne_zero] at h

end Data
end Crossings.Gap

