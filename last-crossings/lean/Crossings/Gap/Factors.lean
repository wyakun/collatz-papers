module
public import Crossings.Gap.Variables
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.Minpoly.Basic

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open scoped nonZeroDivisors
open Polynomial
variable {I : Type}

private theorem primitive_fraction {R F : Type} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] (p : F[X]) (hp : p ≠ 0) :
    ∃ q : R[X], q.IsPrimitive ∧ ∃ a : F, a ≠ 0 ∧
      q.map (algebraMap R F) = C a * p := by
  let t := IsLocalization.integerNormalization R⁰ p
  obtain ⟨b,hb,(ht : t.map (algebraMap R F) = _)⟩ := IsLocalization.integerNormalization_spec R⁰ p
  have ht0 : t ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp
  have hc0 : algebraMap R F t.content ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mt content_eq_zero_iff.mp ht0)
  have hb0 : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb)
  refine ⟨t.primPart, t.isPrimitive_primPart, (algebraMap R F t.content)⁻¹ * algebraMap R F b,
    mul_ne_zero (inv_ne_zero hc0) hb0, ?_⟩
  rw [map_mul, mul_assoc, ← Polynomial.algebraMap_apply, ← Algebra.smul_def, ← ht]
  conv_rhs => arg 2; arg 2; rw [t.eq_C_content_mul_primPart]
  rw [Polynomial.map_mul,map_C,← mul_assoc, ← map_mul,inv_mul_cancel₀ hc0,map_one,one_mul]

private theorem evaluate_frame {x : I → L} (z : L) (P : MvPolynomial (Option I) K)
    {F : IntermediateField K L} (φ : MvPolynomial I K →+* F)
    (he : ∀ p, (φ p : L) = MvPolynomial.aeval x p) :
    MvPolynomial.aeval (fun i => i.elim z x) P =
      aeval z ((MvPolynomial.optionEquivLeft K I P).map φ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [he]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, he]

/-- Gauss's lemma after adjoining an algebraically independent frame.
The generator on the left represents the monic equation on the right
up to a single scalar. -/
theorem frame_polynomial {x : I → L} (hx : AlgebraicIndependent K x) {z : L}
    (hz : IsIntegral (IntermediateField.adjoin K (range x)) z) :
    ∃ P : MvPolynomial (Option I) K, P ≠ 0 ∧
      (∀ Q, MvPolynomial.aeval (fun i => i.elim z x) Q = 0 ↔ P ∣ Q) ∧
      P.degreeOf none = (minpoly (IntermediateField.adjoin K (range x)) z).natDegree ∧
      ∃ a : L, a ≠ 0 ∧ ∀ j,
        MvPolynomial.aeval x ((MvPolynomial.optionEquivLeft K I P).coeff j) =
          a * ((minpoly (IntermediateField.adjoin K (range x)) z).coeff j : L) := by
  let F := IntermediateField.adjoin K (range x)
  let R := MvPolynomial I K
  let e := hx.aevalEquivField
  let φ : R →+* F := e.toRingEquiv.toRingHom.comp (algebraMap R (FractionRing R))
  let _ : Algebra R F := φ.toAlgebra
  let _ : IsFractionRing R F := IsFractionRing.of_algEquiv
    (show FractionRing R ≃ₐ[R] F from { e.toRingEquiv with commutes' := fun _ => rfl })
  let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  have he (p : R) : ((algebraMap R F p : F) : L) = MvPolynomial.aeval x p :=
    hx.aevalEquivField_algebraMap_apply_coe _
  obtain ⟨q,hq,a,ha,eq⟩ := primitive_fraction (R := R) (minpoly F z) (minpoly.ne_zero hz)
  let E := MvPolynomial.optionEquivLeft K I
  refine ⟨E.symm q, (map_ne_zero_iff _ E.symm.injective).mpr hq.ne_zero, ?_, ?_, a,
    (map_ne_zero_iff _ F.val.injective).mpr ha, ?_⟩
  · intro Q
    rw [evaluate_frame z Q (algebraMap R F) he, ← map_dvd_iff E, E.apply_symm_apply,
      hq.dvd_iff_fraction_map_dvd_fraction_map F, eq, C_mul_dvd ha]
    exact ⟨minpoly.dvd _ _,fun h => aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval _ _)⟩
  · rw [← MvPolynomial.natDegree_optionEquivLeft]
    change (E _).natDegree = _
    rw [E.apply_symm_apply, ← natDegree_map_eq_of_injective (IsFractionRing.injective R F) q,
      eq, natDegree_C_mul ha]
  · intro j
    change MvPolynomial.aeval x ((E _).coeff j) = _
    rw [E.apply_symm_apply,← he, ← coeff_map,eq, coeff_C_mul]
    rfl

/-- Descend the equation when its coefficients already lie in a subfield. -/
theorem descend_minpoly {F B : IntermediateField K L} (h : F ≤ B) {z : L}
    (hz : IsIntegral B z) (hc : ∀ j, ((minpoly B z).coeff j : L) ∈ F) :
    IsIntegral F z ∧ (minpoly F z).map (IntermediateField.inclusion h).toRingHom = minpoly B z := by
  let e := (IntermediateField.inclusion h).toRingHom
  have lift : minpoly B z ∈ Polynomial.lifts e := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun j => ⟨⟨_,hc j⟩,rfl⟩
  obtain ⟨p,(hp : p.map e = minpoly B z)⟩ := lift
  have hm : p.Monic := monic_map_iff.mp <| hp.symm ▸ minpoly.monic hz
  have ha : aeval z p = 0 := by
    have E := minpoly.aeval B z
    rw [← hp,aeval_def,eval₂_eq_eval_map,map_map] at E
    rw [aeval_def,eval₂_eq_eval_map]
    exact E
  have hi := hm.isPrimitive.irreducible_of_irreducible_map_of_injective (φ := e) e.injective
    (hp.symm ▸ minpoly.irreducible hz)
  rw [minpoly.eq_of_irreducible_of_monic hi ha hm] at hp
  exact ⟨⟨p,hm,ha⟩,hp⟩

/-- A finite independent frame supporting the entire monic equation. -/
theorem frame_minpoly {z : L} (hz : IsIntegral D.B z) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Lˣ), (∀ i, g i ∈ D.G) ∧
      LinearIndependent ℚ (D.vec ∘ g) ∧
      ∃ h : IntermediateField.adjoin K (range fun i => (g i : L)) ≤ D.B,
        IsIntegral (IntermediateField.adjoin K (range fun i => (g i : L))) z ∧
        (minpoly (IntermediateField.adjoin K (range fun i => (g i : L))) z).map
          (IntermediateField.inclusion h).toRingHom = minpoly D.B z := by
  classical
  let p := minpoly D.B z
  let s := p.support.image (fun j => (p.coeff j : L))
  have hs : ∀ x ∈ s, x ∈ D.B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (p.coeff i).property
  obtain ⟨I,fi,g,hg,hi,hm⟩ := D.lifts s hs
  have h : IntermediateField.adjoin K (range fun i => (g i : L)) ≤ D.B := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    exact D.unit_mem (hg i)
  refine ⟨I,fi,g,hg,hi,h,descend_minpoly h hz ?_⟩
  intro i
  by_cases hn : i ∈ p.support
  · exact hm _ (Finset.mem_image_of_mem _ hn)
  change (p.coeff i : L) ∈ _
  rw [notMem_support_iff.mp hn]
  exact zero_mem _

end Data
end Crossings.Gap

