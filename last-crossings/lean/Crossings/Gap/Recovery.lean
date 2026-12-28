module
public import Crossings.Gap.Branch
public import Crossings.Gap.Preservation

/-! Recovery of all integral elements of the finite-variable field
from the constructed branch data and their trace coordinates. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open HahnSeries Series
attribute [local instance high] HahnSeries.instAlgebra
variable {I k : Type} [Fintype I] [Field k] [Algebra K k] [CharZero K] [CharZero k]
  {g : I → Lˣ} {E : IntermediateField (coordField K g) L}
  {p : PowerBasis (coordField K g) E} {Δ : I → Derivation K E E}

omit [CharZero K] in
theorem branch_expansion (i : I) (b : Branch k p Δ i true)
    (T : D.integralSpace E →ₗ[K] D.integralSpace E) (hT : ∀ x, (T x).val = Δ i x.val) :
    Nonempty (Crossings.Expansion T k) := by
  let s : Fin p.dim := ⟨0,p.dim_pos⟩
  let pos : ℤ → ℚ := fun n => (n:ℚ) / b.m
  have hm : (b.m : ℚ) ≠ 0 := by exact_mod_cast b.hm
  have hp : Injective pos := by
    intro i j he
    exact_mod_cast (div_left_inj₀ hm).mp he
  let c : ℤ → D.integralSpace E →ₗ[K] k := fun n =>
    (coeffMap n).comp ((b.f s).toLinearMap.comp (D.integralSpace E).subtype)
  let f := pos.extend c (fun _ => 0)
  have he (n : ℤ) : f (pos n) = c n := hp.extend_apply _ _ _
  refine ⟨⟨f,?_,?_⟩⟩
  · intro x y eq
    apply Subtype.ext
    apply (b.f s).injective
    ext n
    have h := eq (pos n)
    rw [he] at h
    exact h
  intro r x
  by_cases hr : ∃ n, pos n = r
  · obtain ⟨n,rfl⟩ := hr
    rw [he]
    change (b.f s (T x).val).coeff n = (pos n:K) • (b.f s x.val).coeff n
    rw [hT,b.diagonal,Algebra.smul_def,map_ratCast]
    simp [pos,sign]
  · have hz : f r = 0 := extend_apply' _ _ _ hr
    simp [hz]

omit [CharZero k] in
theorem branch_trace (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (hp : (p.gen:L) ∈ D.O) (b : ∀ i e, Branch k p Δ i e)
    (T : I → D.integralSpace E →ₗ[K] D.integralSpace E)
    (hT : ∀ i x, (T i x).val = Δ i x.val) :
    Nonempty (Crossings.TraceData T (Fin p.dim) (Fin p.dim)) := by
  obtain ⟨q,tr,inj,htr⟩ := D.trace_model hg hi p hp
  let occurs := fun i e (s : Fin p.dim) (x : D.integralSpace E) (r : ℚ) =>
    ∃ n : ℤ, ((b i e).f s x.val).coeff n ≠ 0 ∧ r = (n:ℚ)/(b i e).m
  refine ⟨⟨tr,inj,q,occurs,?_,?_,?_⟩⟩
  · intro i e s x
    let z := (b i e).f s x.val
    obtain ⟨M,hM⟩ := exists_nat_ge (-((z.order:ℚ)/(b i e).m))
    refine ⟨M,?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact (neg_le.mp hM).trans (div_le_div_of_nonneg_right
      (Int.cast_le.mpr (order_le_of_coeff_ne_zero hn)) (Nat.cast_nonneg _))
  · rintro i h e s x _ ⟨n,hn,rfl⟩
    rw [hT] at hn
    exact ⟨n,fun hz => hn ((b h e).support _ _ _ _ hz),rfl⟩
  intro x j a ha i e
  obtain ⟨c,he,hc⟩ := htr x j
  rw [hc] at ha
  obtain ⟨s,l,m,hl,hm,eq⟩ := (b i e).witness (q j).val x.val c he a ha
  refine ⟨s,_,_,⟨l,hl,rfl⟩,⟨m,hm,rfl⟩,?_⟩
  have hne : ((b i e).m : ℚ) ≠ 0 := by exact_mod_cast (b i e).hm
  rw [← add_div,← Int.cast_add,eq,Int.cast_mul]
  cases e <;> simp [sign,neg_div,hne]

theorem frame_recovery [DecidableEq I] [Algebra L k] [IsScalarTower K L k] [IsAlgClosed k]
    (np : Crossings.External.NewtonPuiseux k)
    (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (p : PowerBasis (coordField K g) E) (hp : (p.gen:L) ∈ D.O)
    (δ : I → Derivation K L L) (hδ : ∀ i j, δ i (g j:L) = if j = i then (g j:L) else 0)
    (hO : ∀ i x, x ∈ E → x ∈ D.O → δ i x ∈ D.O) :
    ∀ x : E, (x:L) ∈ D.O → (x:L) ∈ D.B := by
  let F := coordField K g
  let _ : FiniteDimensional F E := p.finite
  have halg (x : E) : IsAlgebraic F (x:L) :=
    (show IsIntegral F (x:L) from (Algebra.IsIntegral.isIntegral x).algebraMap).isAlgebraic
  have hE (i : I) (x : L) (hx : x ∈ E) : δ i x ∈ E :=
    diff_stable (δ i) (fun c => ⟨⟨_,frame_stable hδ i c.property⟩,rfl⟩) (halg ⟨x,hx⟩) hx
  let Δ := fun i => diffRestrict (δ i) (hE i)
  have hΔ (i j : I) : Δ i (algebraMap F E (frameCoord K g j)) =
      if j = i then algebraMap F E (frameCoord K g j) else 0 := by
    apply Subtype.ext
    change δ i (g j:L) = _
    rw [hδ]
    split <;> rfl
  let b := fun i e => Classical.choice (D.branches np hg hi p Δ hΔ i e)
  let S := D.integralSpace E
  let T : I → S →ₗ[K] S := fun i =>
    (Δ i).toLinearMap.restrict (fun x hx => hO i x x.property hx)
  have hT (i) (x : S) : (T i x).val = Δ i x.val := rfl
  let M := Classical.choice (D.branch_trace hg hi hp b T hT)
  let ex := fun i => Classical.choice (D.branch_expansion i (b i true) (T i) (hT i))
  let B : Submodule K S := D.B.toSubalgebra.toSubmodule.comap
    ((E.val.restrictScalars K).toLinearMap.comp S.subtype)
  have comm (i j : I) (x : S) : T i (T j x) = T j (T i x) := by
    refine Subtype.ext (Subtype.ext (diff_commute (δ i) (δ j) ?_ (halg x.val)))
    rintro _ ⟨a,rfl⟩
    have h (u : I) : δ u (g a : L) = (if a = u then (1:K) else 0) • (g a:L) := by
      rw [hδ]
      split <;> simp
    rw [h i,h j,Derivation.map_smul,Derivation.map_smul,h i,h j,smul_comm]
  have descend (x : S) (hx : ∀ i, ∃ r : ℚ, T i x = (r:K) • x) : x ∈ B := by
    refine D.joint_descent hg hi hδ (halg x.val) x.property ?_
    intro i
    obtain ⟨r,hr⟩ := hx i
    exact ⟨r,congrArg (fun y : S => (y.val:L)) hr⟩
  intro x hx
  exact M.recover ex comm B descend ⟨x,hx⟩

omit [CharZero K] in
/-- Changing the base field through an inclusion preserves this membership. -/
theorem frame_inclusion {F : IntermediateField K L} {U : IntermediateField D.B L}
    (h : F ≤ D.B) {y : L} (hy : y ∈ U) {x : L}
    (hx : x ∈ IntermediateField.adjoin F ({y}:Set L)) : x ∈ U := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz => exact (mem_singleton_iff.mp hz).symm ▸ hy
  | algebraMap a => exact U.algebraMap_mem ⟨_,h a.property⟩
  | add _ _ _ _ hm hn => exact U.add_mem hm hn
  | inv _ _ hm => exact U.inv_mem hm
  | mul _ _ _ _ hm hn => exact U.mul_mem hm hn

/-- The contradiction at the end of Lemma 3.2. The external theorem
is used only in the coefficient field which is the algebraic closure of L. -/
theorem short_eq_bot
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      Crossings.External.NewtonPuiseux k)
    {U : IntermediateField D.B L} [FiniteDimensional D.B U] (hs : D.Short U) :
    U = ⊥ := by
  classical
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨y,hy,ho,_,eq⟩ := hs 1 one_pos
  have alg : IsAlgebraic D.B y := (Algebra.IsAlgebraic.isAlgebraic (⟨y,hy⟩ : U)).algHom U.val
  obtain ⟨I,fi,g,hg,hi,h,hint,_⟩ := D.frame_minpoly alg.isIntegral
  obtain ⟨δ,hd,hδ⟩ := D.frame_derivations hg hi
  let p := IntermediateField.adjoin.powerBasis hint
  have hh := D.frame_recovery (np (AlgebraicClosure L)) hg hi p ho δ hδ
    (fun i _ hx hxO => D.preserve hs (hd i) (D.frame_inclusion h hy hx) hxO) p.gen ho
  rw [← eq,IntermediateField.adjoin_simple_eq_bot_iff,IntermediateField.mem_bot]
  exact ⟨⟨y,hh⟩,rfl⟩

end Data
end Crossings.Gap

