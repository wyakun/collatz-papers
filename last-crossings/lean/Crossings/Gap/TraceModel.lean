module
public import Crossings.Gap.Chart
public import Crossings.Gap.TraceBounds
public import Crossings.Traces

/-! Trace decompositions over an arbitrary splitting extension and
coordinates of integral elements on a finite frame. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
open Function Set

section Splitting
variable {F E M : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [Field M] [Algebra F M]

theorem split_traces (p : PowerBasis F E)
    (hs : ((minpoly F p.gen).map (algebraMap F M)).Splits) :
    ∃ f : Fin p.dim → E →ₐ[F] M,
      ∀ x, algebraMap F M (Algebra.trace F E x) = ∑ i, f i x := by
  let _ : FiniteDimensional F E := p.finite
  let _ : Fintype (E →ₐ[F] M) := PowerBasis.AlgHom.fintype p
  have hcard : Fintype.card (E →ₐ[F] M) = p.dim := by
    rw [← Nat.card_eq_fintype_card]
    exact AlgHom.natCard_of_powerBasis p (Algebra.IsSeparable.isSeparable F _) hs
  let c := (Fintype.equivFinOfCardEq hcard).symm
  let T := AlgebraicClosure M
  let α := IsScalarTower.toAlgHom F M T
  let g := fun i => α.comp (c i)
  have hg : Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, AlgHom.card, p.finrank]
    refine ⟨?_,rfl⟩
    intro i j he
    exact c.injective (AlgHom.ext fun x => α.injective (DFunLike.congr_fun he x))
  refine ⟨c, fun x => α.injective ?_⟩
  change α (algebraMap F M (Algebra.trace F E x)) = α (∑ i, c i x)
  rw [α.commutes, trace_eq_sum_embeddings, map_sum]
  exact (Fintype.sum_equiv (Equiv.ofBijective g hg) _ _ (fun i => rfl)).symm

theorem trace_coordinates_inj (p : PowerBasis F E) {x y : E}
    (eq : ∀ i, Algebra.trace F E (p.basis i * x) = Algebra.trace F E (p.basis i * y)) :
    x = y := by
  let _ : FiniteDimensional F E := p.finite
  have h : Algebra.traceForm F E x = Algebra.traceForm F E y := by
    apply p.basis.ext
    intro i
    rw [Algebra.traceForm_apply,Algebra.traceForm_apply,mul_comm x,mul_comm y,eq]
  exact sub_eq_zero.mp ((traceForm_nondegenerate F E).1 _ (by simp [map_sub,h]))

end Splitting
namespace Data
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)
  {I : Type} [Fintype I] {g : I → Lˣ}
open Submodule

variable {E : IntermediateField (coordField K g) L}

theorem frame_trace [FiniteDimensional (coordField K g) E]
    (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    {x : E} (ho : (x:L) ∈ D.O) :
    (Algebra.trace (coordField K g) E x : L) ∈ span K (range (laurentMon g)) := by
  by_cases h0 : (x:L) = 0
  · have hx : x = 0 := Subtype.ext h0
    simp [hx]
  have hint : IsIntegral (coordField K g) (x:L) := (Algebra.IsIntegral.isIntegral x).algebraMap
  have hcoeff := (D.frame_coeff hg hi h0 ho hint ((minpoly (coordField K g) x).natDegree - 1)).1
  have he : minpoly (coordField K g) (x:L) = minpoly (coordField K g) x :=
    minpoly.algHom_eq E.val E.val.injective x
  rw [he] at hcoeff
  change (coordField K g).val _ ∈ _
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, map_mul,map_natCast,map_neg,← nsmul_eq_mul]
  refine nsmul_mem (Submodule.neg_mem _ ?_) _
  rw [Polynomial.nextCoeff]
  split
  · simp
  · exact hcoeff

def integralSpace {F : IntermediateField K L} (E : IntermediateField F L) : Submodule K E :=
  D.O.toSubmodule.comap (E.val.restrictScalars K).toLinearMap

theorem trace_model [CharZero K] (hg : ∀ i, g i ∈ D.G)
    (hi : LinearIndependent ℚ (D.vec ∘ g))
    (p : PowerBasis (coordField K g) E) (hp : (p.gen:L) ∈ D.O) :
    ∃ q : Fin p.dim → D.integralSpace E,
    ∃ tr : D.integralSpace E →ₗ[K] (Fin p.dim → (I → ℤ) → K),
      Injective tr ∧ ∀ x j, ∃ c : (I → ℤ) →₀ K,
        c.sum (fun a b => b • laurentMon g a) =
          (Algebra.trace (coordField K g) E ((q j).val * x.val) : L) ∧
        ∀ a, tr x j a = c a := by
  let _ : FiniteDimensional (coordField K g) E := p.finite
  let q : Fin p.dim → D.integralSpace E := fun j => ⟨p.basis j,by
    change E.val (p.basis j) ∈ D.O
    rw [p.basis_eq_pow,map_pow]
    exact D.O.pow_mem hp _⟩
  let f : Fin p.dim → D.integralSpace E →ₗ[K] L := fun j =>
    (coordField K g).val.toLinearMap.comp
      (((Algebra.traceForm (coordField K g) E (p.basis j)).restrictScalars K).comp
        (D.integralSpace E).subtype)
  have hf (j) (x) : f j x ∈ span K (range (laurentMon g)) :=
    D.frame_trace hg hi (x := (q j).val * x.val) (D.O.mul_mem (q j).property x.property)
  let c := fun j => (D.laurentMon_independent hg hi).repr.comp
    ((f j).codRestrict (span K (range (laurentMon g))) (hf j))
  have hc (j) (x) : (c j x).sum (fun a b => b • laurentMon g a) = f j x :=
    (D.laurentMon_independent hg hi).linearCombination_repr _
  let tr := LinearMap.pi fun j => (Finsupp.lcoeFun (R := K)).comp (c j)
  refine ⟨q,tr,?_,fun x j => ⟨c j x,hc j x,fun _ => rfl⟩⟩
  intro x y eq
  apply Subtype.ext
  apply trace_coordinates_inj p
  intro i
  apply (coordField K g).val.injective
  change f i x = f i y
  have he : c i x = c i y := Finsupp.ext (fun a => congrFun (congrFun eq i) a)
  rw [← hc,← hc,he]

end Data
end Crossings.Gap

