module
public import Crossings.Gap.Conjugates
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Polynomial

/-- Ring of nonnegative values at a standard place. -/
def wRing (v : V) : ValuationSubring L where
  carrier := {x | 0 ≤ D.w v x}
  zero_mem' := (D.w_zero v).symm.le
  one_mem' := (D.w_one v).symm.le
  neg_mem' := by
    intro x hx
    change 0 ≤ D.w v (-x)
    rw [D.w_neg]
    exact hx
  add_mem' := by
    intro x y hx hy
    change 0 ≤ D.w v (x+y)
    by_cases h : x = 0
    · rw [h,zero_add]; exact hy
    by_cases k : y = 0
    · rw [k,add_zero]; exact hx
    by_cases s : x+y = 0
    · rw [s,D.w_zero]
    exact (le_min hx hy).trans (D.w_add _ _ _ h k s)
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ D.w v (x*y)
    by_cases h : x = 0
    · simp [h,D.w_zero]
    by_cases k : y = 0
    · simp [k,D.w_zero]
    rw [D.w_mul _ _ _ h k]
    exact add_nonneg hx hy
  mem_or_inv_mem' := by
    intro x
    change 0 ≤ D.w v x ∨ 0 ≤ D.w v x⁻¹
    rw [D.w_inv,neg_nonneg]
    exact le_total _ _

private theorem integral_sum_roots {J : Type} [Fintype J] (A : Subring L)
    {p : L[X]} (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ A)
    (x : J → AlgebraicClosure L) (h : ∀ i, aeval (x i) p = 0)
    {y : L} (hy : algebraMap L (AlgebraicClosure L) y = ∑ i, x i) :
    IsIntegral A y := by
  have lift : p ∈ Polynomial.lifts (algebraMap A L) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_,hc i⟩,rfl⟩
  obtain ⟨q,(hq : q.map (algebraMap A L) = p)⟩ := lift
  let f := IsScalarTower.toAlgHom A L (AlgebraicClosure L)
  rw [← isIntegral_algHom_iff f f.injective]
  change IsIntegral A (algebraMap L (AlgebraicClosure L) y)
  rw [hy]
  refine IsIntegral.sum x fun i _ => ⟨q,monic_of_injective (FaithfulSMul.algebraMap_injective A L)
    (hq.symm ▸ hp),?_⟩
  change aeval (x i) q = 0
  rw [← aeval_map_algebraMap L,hq,h]

/-- A sum of conjugates which lies back in L is integral, and each
valuation of a nonzero sum is bounded below by that of the original
element. Multiplicities are allowed. No valuation on the algebraic
closure needs to be chosen. -/
theorem control_roots {z : L} (hz : IsAlgebraic D.B z) (ho : z ∈ D.O)
    {J : Type} [Fintype J] (x : J → AlgebraicClosure L)
    (h : ∀ i, aeval (x i) (minpoly D.B z) = 0)
    {y : L} (hy : algebraMap L (AlgebraicClosure L) y = ∑ i, x i) :
    y ∈ D.O ∧ (y ≠ 0 → ∀ v, D.w v z ≤ D.w v y) := by
  let p := (minpoly D.B z).map (algebraMap D.B L)
  have hp : p.Monic := (minpoly.monic hz.isIntegral).map _
  have hroot (i : J) : aeval (x i) p = 0 := by rw [aeval_map_algebraMap,h]
  have hcoeff (i) : p.coeff i ∈ D.O.toSubring := by
    rw [coeff_map]
    exact (D.minpoly_coeff hz ho i).1
  refine ⟨D.integral _ (integral_sum_roots _ hp hcoeff _ hroot hy),?_⟩
  intro hn v
  have hnz : z ≠ 0 := by
    rintro rfl
    have he (i : J) : x i = 0 := by simpa [minpoly.zero] using h i
    simp [he] at hy
    exact hn hy
  let q := p.scaleRoots z⁻¹
  let A := (D.wRing v).toSubring
  have hqc (i : ℕ) : q.coeff i ∈ A := by
    rw [coeff_scaleRoots]
    by_cases hzero : p.coeff i = 0
    · rw [hzero,zero_mul]
      exact A.zero_mem
    have hle : i ≤ p.natDegree := le_of_not_gt fun h => hzero (coeff_eq_zero_of_natDegree_lt h)
    change 0 ≤ D.w v _
    rw [D.w_mul v _ _ hzero (pow_ne_zero _ (inv_ne_zero hnz)),D.w_pow,D.w_inv,
      Nat.cast_sub hle,coeff_map,natDegree_map]
    rw [coeff_map] at hzero
    have hb := (D.minpoly_coeff hz ho i).2 hzero v
    change 0 ≤ D.w v ((minpoly D.B z).coeff i : L) + _
    linarith
  let X := fun i => algebraMap L (AlgebraicClosure L) z⁻¹ * x i
  have hX (i : J) : aeval (X i) q = 0 := scaleRoots_eval₂_eq_zero _ (hroot i)
  have he : algebraMap L (AlgebraicClosure L) (z⁻¹ * y) = ∑ i, X i := by
    rw [map_mul,hy,Finset.mul_sum]
  have hint := integral_sum_roots A ((monic_scaleRoots_iff _).mpr hp) hqc _ hX he
  let _ : IsFractionRing A L := inferInstanceAs (IsFractionRing (D.wRing v) L)
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed A) hint
  have hw : 0 ≤ D.w v (z⁻¹ * y) := hb ▸ b.property
  rw [D.w_mul v _ _ (inv_ne_zero hnz) hn, D.w_inv] at hw
  linarith

/-- The trace divided by the extension degree. -/
def meanTrace (F H : Type) [Field F] [Field H] [Algebra F H] : H →ₗ[F] F :=
  (Module.finrank F H : F)⁻¹ • Algebra.trace F H

@[simp] theorem meanTrace_algebraMap (F H : Type) [Field F] [CharZero F]
    [Field H] [Algebra F H] [FiniteDimensional F H] (x : F) :
    meanTrace F H (algebraMap F H x) = x := by
  have hn : (Module.finrank F H : F) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [meanTrace,LinearMap.smul_apply,Algebra.trace_algebraMap,nsmul_eq_mul,smul_eq_mul]
  rw [inv_mul_cancel_left₀ hn]

section Mean

variable {F : Type} [Field F] [Algebra D.B F] [Algebra F L] [IsScalarTower D.B F L]
    {E : IntermediateField F L}

private theorem embedding_root (z : E) (f : E →ₐ[F] AlgebraicClosure L) :
    aeval (f z) (minpoly D.B (z : L)) = 0 := by
  let _ : IsScalarTower D.B F (AlgebraicClosure L) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply D.B L,IsScalarTower.algebraMap_apply F L,
      IsScalarTower.algebraMap_apply D.B F L]
  let g := E.val.restrictScalars D.B
  change aeval ((f.restrictScalars D.B) z) (minpoly D.B (g z)) = 0
  rw [aeval_algHom_apply,minpoly.algHom_eq g g.injective,minpoly.aeval,map_zero]

variable [CharZero F] [FiniteDimensional F E]

theorem trace_control {z : E} (hz : IsAlgebraic D.B (z : L)) (ho : (z : L) ∈ D.O) :
    let y := algebraMap F L (Algebra.trace F E z)
    y ∈ D.O ∧ (y ≠ 0 → ∀ v, D.w v (z : L) ≤ D.w v y) := by
  apply D.control_roots hz ho _ (D.embedding_root z)
  rw [← IsScalarTower.algebraMap_apply F L,trace_eq_sum_embeddings]

theorem meanTrace_control {z : E} (hz : IsAlgebraic D.B (z : L)) (ho : (z : L) ∈ D.O) :
    let y := algebraMap F L (meanTrace F E z)
    y ∈ D.O ∧ (y ≠ 0 → ∀ v, D.w v (z : L) ≤ D.w v y) := by
  let c : K := (Module.finrank F E : K)⁻¹
  let t := algebraMap F L (Algebra.trace F E z)
  have eq : algebraMap F L (meanTrace F E z) = c • t := by
    simp [c,t,meanTrace,Algebra.smul_def]
  obtain ⟨ht,hw⟩ := D.trace_control hz ho
  dsimp only
  rw [eq]
  refine ⟨D.O.smul_mem ht _,?_⟩
  intro ne v
  rw [D.w_smul v (show c ≠ 0 from fun h => ne (by simp [h]))]
  exact hw (fun h => ne (by rw [show t = 0 from h,smul_zero])) _
end Mean

section Projection
open IntermediateField
variable [CharZero K]

/-- Projection of z to F by the normalized trace from F(z). -/
def project (F : IntermediateField D.B L) (z : L) : L :=
  algebraMap F L (meanTrace F (IntermediateField.adjoin F ({z} : Set L)) (AdjoinSimple.gen F z))

omit [CharZero K] in
theorem project_mem (F : IntermediateField D.B L) (z : L) : D.project F z ∈ F :=
  (meanTrace F (IntermediateField.adjoin F ({z} : Set L)) (AdjoinSimple.gen F z)).property

/-- For fixed z, the trace average has only finitely many possibilities
even when the receiving subfield is allowed to vary. -/
theorem project_finite {z : L} (hz : IsAlgebraic D.B z) :
    (range fun F => D.project F z).Finite := by
  classical
  let M := AlgebraicClosure L
  let T := (minpoly D.B z).rootSet_finite (AlgebraicClosure L)
  let avg := fun s : Finset M => (s.card : M)⁻¹ * ∑ x ∈ s, x
  let j := algebraMap L M
  have hf : (j ⁻¹' (avg '' ↑(T.toFinset.powerset))).Finite :=
    (T.toFinset.powerset.finite_toSet.image avg).preimage j.injective.injOn
  refine hf.subset ?_
  rintro _ ⟨F,rfl⟩
  let E := IntermediateField.adjoin F ({z} : Set L)
  let p : PowerBasis F E := IntermediateField.adjoin.powerBasis (hz.tower_top F).isIntegral
  let _ : FiniteDimensional F E := p.finite
  let x := fun σ : E →ₐ[F] M => σ p.gen
  have inj : Injective x := fun _ _ h => p.algHom_ext h
  let s := Finset.univ.image x
  refine ⟨s,Finset.mem_powerset.mpr ?_,?_⟩
  · intro t ht
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp ht
    exact T.mem_toFinset.mpr (Polynomial.mem_rootSet.mpr
      ⟨minpoly.ne_zero hz.isIntegral,D.embedding_root p.gen σ⟩)
  change avg s = algebraMap L M (algebraMap F L (meanTrace F E p.gen))
  unfold avg s
  rw [Finset.card_image_of_injective _ inj, Finset.sum_image inj.injOn,
    Finset.card_univ,AlgHom.card,← IsScalarTower.algebraMap_apply F L M]
  simp only [meanTrace,LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,
    trace_eq_sum_embeddings,x]
end Projection

end Data
end Crossings.Gap

