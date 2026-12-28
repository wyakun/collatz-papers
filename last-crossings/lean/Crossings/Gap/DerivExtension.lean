module
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Tactic.FieldSimp

/-! Construction of Euler derivations in a characteristic-zero overfield. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
open Set Function
open scoped Differential nonZeroDivisors

variable {K F L : Type} [Field K] [Field L] [Field F]

section Algebraic

open IntermediateField
variable (F L) [CharZero F] [Differential F] [Algebra F L] [Algebra.IsAlgebraic F L]

private def algebraicDiff (x : L) : L :=
  let _ : FiniteDimensional F (IntermediateField.adjoin F ({x} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  ↑((AdjoinSimple.gen F x)′ : IntermediateField.adjoin F ({x} : Set L))

private theorem algebraicDiff_eq (E : IntermediateField F L)
    [FiniteDimensional F E] (x : E) : algebraicDiff F L x = ↑(x′ : E) := by
  let _ : FiniteDimensional F (IntermediateField.adjoin F ({(x:L)} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (x:L))
  let f := IntermediateField.inclusion (adjoin_simple_le_iff.mpr x.property)
  exact congrArg E.val (Differential.algHom_deriv' (A := F) f f.injective (AdjoinSimple.gen F (x : L)))

private theorem algebraicDiff_ops (x y : L) :
    algebraicDiff F L (x+y) = algebraicDiff F L x + algebraicDiff F L y ∧
    algebraicDiff F L (x*y) = x * algebraicDiff F L y + y * algebraicDiff F L x := by
  let E := IntermediateField.adjoin F ({x,y} : Set L)
  let _ : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  let a : E := ⟨x,IntermediateField.subset_adjoin F _ (by simp)⟩
  let b : E := ⟨y,IntermediateField.subset_adjoin F _ (by simp)⟩
  generalize hd : algebraicDiff F L = d
  have h (z : E) : d z = ↑(z′ : E) := hd ▸ algebraicDiff_eq F L E z
  constructor
  · change d (↑(a+b) : L) = d a + d b
    rw [h,h,h,map_add]
    rfl
  · change d (↑(a*b) : L) = a.val * d b + b.val * d a
    rw [h,h,h,Derivation.leibniz]
    rfl

private theorem algebraicDiff_map (c : F) :
    algebraicDiff F L (algebraMap F L c) = algebraMap F L c′ := by
  let E : IntermediateField F L := ⊥
  exact (algebraicDiff_eq F L E (algebraMap F E c)).trans
    (congrArg E.val (deriv_algebraMap (A := F) (B := E) c))

end Algebraic

section Extend

variable [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [CharZero F] [Algebra.IsAlgebraic F L]

theorem extend_algebraic (d : Derivation K F F) :
    ∃ D : Derivation K L L, ∀ x, D (algebraMap F L x) = algebraMap F L (d x) := by
  let _ : Differential F := ⟨d.restrictScalars ℤ⟩
  let D : L →ₗ[K] L :=
    { toFun := algebraicDiff F L
      map_add' := fun x y => (algebraicDiff_ops F L x y).1
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply,Algebra.smul_def,algebraicDiff_ops,
          IsScalarTower.algebraMap_apply K F L,algebraicDiff_map]
        change _ + x * algebraMap F L (d (algebraMap K F a)) = _
        rw [Derivation.map_algebraMap,map_zero,mul_zero,add_zero] }
  exact ⟨Derivation.mk' D (fun a b => (algebraicDiff_ops F L a b).2),algebraicDiff_map F L⟩

end Extend

section Rational

open TrivSqZeroExt MvPolynomial

variable {I : Type} [Algebra K F]

private theorem derivation_of_dual (φ : F →+* DualNumber F)
    (proj : ∀ x, (φ x).fst = x) (const : ∀ c : K, (φ (algebraMap K F c)).snd = 0) :
    ∃ d : Derivation K F F, ∀ x : F, d x = (φ x).snd := by
  let δ : F →ₗ[K] F :=
    { toFun := fun x => (φ x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, Algebra.smul_def,map_mul,snd_mul,proj, const,smul_zero,
          add_zero,smul_eq_mul,Algebra.smul_def] }
  refine ⟨Derivation.mk' δ ?_,fun x => rfl⟩
  intro x y
  change (φ (x*y)).snd = x • (φ y).snd + y • (φ x).snd
  rw [map_mul,snd_mul,proj,proj,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,
    smul_eq_mul,smul_eq_mul,mul_comm (φ x).snd]

/-- Differentiation of a rational function field by lifting to the dual
numbers. The evaluation has nonzero first coordinate on each denominator. -/
private theorem derivation_fraction [Algebra (MvPolynomial I K) F]
    [IsFractionRing (MvPolynomial I K) F]
    (hc : ∀ c : K, algebraMap (MvPolynomial I K) F (C c) = algebraMap K F c) (a : I → F) :
    ∃ d : Derivation K F F, ∀ i, d (algebraMap (MvPolynomial I K) F (X i)) = a i := by
  let R := MvPolynomial I K
  let x := fun i => algebraMap R F (X i)
  let lift : I → DualNumber F := fun i => (x i, a i)
  let f : MvPolynomial I K →ₐ[K] DualNumber F :=
    aeval (R := K) (S₁ := DualNumber F) lift
  let g := (fstHom K F F).toRingHom
  have eq : g.comp f.toRingHom = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (f (C c)).fst = _
      unfold f
      rw [aeval_C,hc]
      rfl
    · intro i
      change (f (X i)).fst = _
      unfold f
      rw [aeval_X]
      rfl
  have unit : ∀ y : R⁰, IsUnit (f.toRingHom y.val) := by
    intro y
    rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
    change (g.comp f.toRingHom) y.val ≠ 0
    rw [eq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero y.property)
  let φ : F →+* DualNumber F := IsLocalization.lift unit
  have hφ (p : R) : φ (algebraMap R F p) = f p := IsLocalization.lift_eq unit _
  have hproj : g.comp φ = RingHom.id F := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro p
    change g (φ (algebraMap R F p)) = algebraMap R F p
    rw [hφ]
    exact DFunLike.congr_fun eq p
  have hconst (c : K) : (φ (algebraMap K F c)).snd = 0 := by
    rw [← hc,hφ]
    unfold f
    rw [aeval_C]
    rfl
  obtain ⟨d,hd⟩ := derivation_of_dual φ (fun x => DFunLike.congr_fun hproj x) hconst
  exact ⟨d,fun i => by rw [hd,hφ]; unfold f; rw [aeval_X]; rfl⟩

end Rational

section Existence

variable [Algebra K L] {I : Type}
open MvPolynomial

private theorem derivation_basis [CharZero K] {x : I → L}
    (hx : IsTranscendenceBasis K x) (a : I → K) :
    ∃ d : Derivation K L L, ∀ i, d (x i) = a i • x i := by
  let F := IntermediateField.adjoin K (range x)
  let R := MvPolynomial I K
  let e := hx.1.aevalEquivField
  let φ : R →+* F := e.toRingEquiv.toRingHom.comp (algebraMap R (FractionRing R))
  let _ : Algebra R F := φ.toAlgebra
  let _ : IsFractionRing R F := IsFractionRing.of_algEquiv
    (show FractionRing R ≃ₐ[R] F from { e.toRingEquiv with commutes' := fun _ => rfl })
  have he (p : R) : algebraMap F L (algebraMap R F p) = aeval x p :=
    hx.1.aevalEquivField_algebraMap_apply_coe _
  have hc (c : K) : algebraMap R F (C c) = algebraMap K F c := by
    apply (algebraMap F L).injective
    rw [he,aeval_C,← IsScalarTower.algebraMap_apply]
  let y := fun i => algebraMap R F (X i)
  obtain ⟨δ,hδ⟩ := derivation_fraction hc (fun i => a i • y i)
  let _ : Algebra.IsAlgebraic F L := hx.isAlgebraic_field
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨d,hd⟩ := extend_algebraic (L := L) δ
  refine ⟨d,fun i => ?_⟩
  have hv : algebraMap F L (y i) = x i := (he _).trans (aeval_X _ _)
  rw [← hv,hd,show δ (y i) = a i • y i from hδ i,Algebra.smul_def,map_mul,
    ← IsScalarTower.algebraMap_apply,Algebra.smul_def]

/-- Prescribe Euler factors on an arbitrary algebraically independent
family. Extend a transcendence basis and then pass through all finite
subextensions of the remaining algebraic extension. -/
theorem euler_exists [CharZero K] {x : I → L}
    (hx : AlgebraicIndependent K x) (a : I → K) :
    ∃ d : Derivation K L L, ∀ i, d (x i) = a i • x i := by
  classical
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn K id (range x) from hx.to_subtype_range)
  obtain ⟨d,hd⟩ := derivation_basis hb (fun y => Function.extend x a (fun _ => 0) y.val)
  refine ⟨d,fun i => ?_⟩
  simpa only [hx.injective.extend_apply] using hd ⟨x i,hs (mem_range_self _)⟩

end Existence

end Crossings.Gap

