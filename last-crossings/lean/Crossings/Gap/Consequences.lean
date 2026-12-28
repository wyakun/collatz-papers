module
public import Crossings.Gap.Uniform
public import Crossings.Gap.Expansion
public import Crossings.Arithmetic.ArithmeticData

/-! The statements of §3 in the original rational ultrapower, including
the height form and the corollary about small integral bases. -/
@[expose] public section
noncomputable section
namespace Crossings
open Set Function

namespace Gap.Data

variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

/-- The weight representation of Γ, with its rational vector space structure. -/
def weightSpace : Submodule ℚ (V → ℝ) where
  carrier := D.vectors
  zero_mem' := ⟨1,D.G.one_mem,funext D.w_one⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨g*u,D.G.mul_mem hg hu,D.vec_mul _ _⟩
  smul_mem' := by
    rintro c _ ⟨g,hg,rfl⟩
    exact D.vec_scale hg c

theorem vec_eq_iff {g u : Lˣ} (hg : g ∈ D.G) (hu : u ∈ D.G) :
    D.vec g = D.vec u ↔ ∃ c : K, c ≠ 0 ∧ (g:L) = c • (u:L) := by
  constructor
  · intro h
    obtain ⟨c,r⟩ := D.quotient_small hg hu (congrFun h)
    exact ⟨c,fun e => g.ne_zero (by rw [r,e,zero_smul]),r⟩
  rintro ⟨c,hc,r⟩
  funext v
  exact (congrArg (D.w v) r).trans (D.w_smul _ hc _)

theorem weightSpace_derivation [CharZero K] (χ : D.weightSpace →ₗ[ℚ] ℚ) :
    ∃ δ : Derivation K L L, ∀ (g : Lˣ) (hg : g ∈ D.G),
      δ (g:L) = (χ ⟨D.vec g,g,hg,rfl⟩ : K) • (g:L) := by
  obtain ⟨c,hc⟩ := χ.exists_extend
  obtain ⟨δ,hδ⟩ := D.character_derivation c
  refine ⟨δ,?_⟩
  intro g hg
  have h : c (D.vec g) = χ ⟨D.vec g,g,hg,rfl⟩ :=
    LinearMap.congr_fun hc (⟨D.vec g,g,hg,rfl⟩ : D.weightSpace)
  rw [hδ g hg,h]

theorem frame_laurent_iff {I : Type} [Fintype I] {g : I → Lˣ}
    (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g)) {z : L} :
    z ∈ coordField K g ∧ z ∈ D.O ↔ z ∈ Submodule.span K (range (laurentMon g)) := by
  refine ⟨fun h => D.frame_laurent hg hi h.1 h.2,fun h => ⟨?_,?_⟩⟩
  · have hle : Submodule.span K (range (laurentMon g)) ≤
        (coordField K g).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a,rfl⟩
      exact (coordField K g).prod_mem fun i _ => (coordField K g).toSubfield.zpow_mem
        (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩) _
    exact hle h
  · exact D.span_products_le (Submodule.span_mono (D.laurentMon_product hg) h)

end Gap.Data

namespace Arithmetic.Scale
open Filter External
variable {U : Ultrafilter ℕ} (s : Scale U) (st : Schlickewei)

include st

/-- Lemma 3.1 on the rational sequences. -/
theorem integral_combination {z : s.L} :
    z ∈ s.B ∧ z ∈ s.O ↔
      z ∈ Submodule.span s.K {x : s.L | ∃ P, Pure P x.val} := by
  have eq : (s.data st).products = {x : s.L | ∃ P, Pure P x.val} := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    rintro ⟨P,h⟩
    have hn : x ≠ 0 := fun he => h.nz (congrArg Subtype.val he)
    exact ⟨Units.mk0 x hn,⟨P,h⟩,rfl⟩
  rw [← eq]
  exact (s.data st).base_iff

theorem integral_minpoly {z : s.L} (hz : IsAlgebraic s.B z) (ho : z ∈ s.O) (j : ℕ) :
    let p := minpoly s.B z
    (p.coeff j : s.L) ∈ s.O ∧
      ((p.coeff j : s.L) ≠ 0 → ∀ v,
        ((p.natDegree : ℝ) - j) * s.w v z ≤ s.w v (p.coeff j : s.L)) :=
  (s.data st).minpoly_coeff hz ho j

theorem integral_conjugate_weight {Ω : Type*} [Field Ω] [Algebra s.B Ω] (v : Place)
    (q : Ω → ℝ) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → q (a*b) = q a + q b)
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → min (q a) (q b) ≤ q (a+b))
    (extendsB : ∀ c : s.B, q (algebraMap s.B Ω c) = s.w v (c:s.L))
    {z : s.L} (hz : IsAlgebraic s.B z) (hn : z ≠ 0) {x : Ω}
    (he : Polynomial.aeval x (minpoly s.B z) = 0) :
    q x = s.w v z := by
  let _ : Algebra (s.data st).B Ω := inferInstanceAs (Algebra s.B Ω)
  exact (s.data st).conjugate_weight v q mul add extendsB hz hn he

variable (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
  (E : IntermediateField s.B s.L) [FiniteDimensional s.B E]
include np

/-- Lemma 3.2 for the normalized outside cost λ. -/
theorem gap :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ E, z ∈ s.O → s.e z⁻¹ < η → z ∈ s.B := by
  let F : IntermediateField (s.data st).B s.L := E
  let _ : FiniteDimensional (s.data st).B F := inferInstanceAs (FiniteDimensional s.B E)
  exact (s.data st).gap np F

/-- Lemma 3.2 for normalized height. -/
theorem gap_height :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ E, z ∈ s.O → s.h z < η → z ∈ s.B := by
  obtain ⟨η,hη,bound⟩ := s.gap st np E
  exact ⟨η,hη,fun z hz ho h => bound z hz ho (((s.e_le _).trans_eq (s.h_inv z)).trans_lt h)⟩

/-- A fixed finite extension admitting integral vector-space bases of
arbitrarily small height is trivial. -/
theorem small_integral_bases
    (h : ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Fintype I) (b : Module.Basis I s.B E),
      ∀ i, (b i:s.L) ∈ s.O ∧ s.h (b i) < ε) : E = ⊥ := by
  obtain ⟨η,hη,bound⟩ := s.gap_height st np E
  obtain ⟨I,_,b,hb⟩ := h η hη
  refine bot_unique ?_
  intro z hz
  let x : E := ⟨z,hz⟩
  change E.val x ∈ (⊥ : IntermediateField s.B s.L)
  rw [← b.sum_repr x,map_sum]
  apply IntermediateField.sum_mem
  intro i _
  rw [Algebra.smul_def,map_mul,E.val.commutes]
  refine IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
    (IntermediateField.mem_bot.mpr ?_)
  exact ⟨⟨_,bound _ (b i).property (hb i).1 (hb i).2⟩,rfl⟩

end Arithmetic.Scale

end Crossings
