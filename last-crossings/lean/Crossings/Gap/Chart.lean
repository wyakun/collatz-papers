module
public import Crossings.Gap.SeriesDerivation
public import Crossings.Gap.Descent

/-! Coordinate substitutions preserving all original variables in the
coefficient field. Distinct monomials cannot cancel at a common order. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open HahnSeries Series
attribute [local instance high] HahnSeries.instAlgebra
variable {I k : Type} [Field k] [Algebra K k] [Algebra L k] [IsScalarTower K L k]
variable {g : I → Lˣ}

section single
variable {J : Type} {z : J → k}

theorem single_sum_nonzero (hz : LinearIndependent K z) (d : J → ℤ)
    (s : Finset J) (c : J → K) (j : J) (hj : j ∈ s) (hc : c j ≠ 0) :
    (∑ a ∈ s, c a • single (d a) (z a)).coeff (d j) ≠ 0 := by
  intro h
  have he : ∑ a ∈ s, (if d j = d a then c a else 0) • z a = 0 := by
    rw [← h, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_smul, coeff_single]
    split <;> simp
  have h' := linearIndependent_iff'.mp hz _ _ he j hj
  exact hc (by simpa using h')

theorem single_independent (hz : LinearIndependent K z) (d : J → ℤ) :
    LinearIndependent K (fun i => single (d i) (z i)) := by
  refine linearIndependent_iff'.mpr fun s c h j hj => ?_
  by_contra hn
  apply single_sum_nonzero hz d s c j hj hn
  rw [h, coeff_zero]

end single

variable [Fintype I]

theorem prod_single_zpow (d : I → ℤ) (u : I → k) (a : I → ℤ) :
    ∏ i, single (d i) (u i) ^ (a i) =
      single (∑ i, a i * d i) (∏ i, (u i) ^ a i) := by
  induction (Finset.univ : Finset I) using Finset.cons_induction with
  | empty => simp
  | cons i s h ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, ih, single_zpow, single_mul_single]

variable (k) in
theorem transferred_independent (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g)) :
    LinearIndependent K (fun a => algebraMap L k (laurentMon g a)) :=
  (D.laurentMon_independent hg hi).map' (IsScalarTower.toAlgHom K L k).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraMap L k).injective)

variable (k) in
theorem series_independent (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (d : I → ℤ) : AlgebraicIndependent K (fun i => single (d i) (algebraMap L k (g i))) := by
  let u := fun a : I →₀ ℕ => fun i => (a i : ℤ)
  have hu : Injective u := by
    intro a b h
    ext i
    exact_mod_cast (show (a i : ℤ) = (b i : ℤ) from congrFun h i)
  let z := fun a : I →₀ ℕ => single (∑ i, u a i * d i) (algebraMap L k (laurentMon g (u a)))
  have hz : LinearIndependent K z := single_independent
    ((D.transferred_independent k hg hi).comp u hu) (fun a => ∑ i, u a i * d i)
  let F := (MvPolynomial.aeval (R := K)
    (fun i => single (d i) (algebraMap L k (g i)))).toLinearMap
  let b := MvPolynomial.basisMonomials I K
  have eq : b.constr K z = F := by
    refine b.constr_eq K fun a => ?_
    simp only [F,b,z,MvPolynomial.coe_basisMonomials,AlgHom.toLinearMap_apply,
      MvPolynomial.aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simpa [u,laurentMon,map_prod] using
      (prod_single_zpow d (fun i => algebraMap L k (g i)) (u a)).symm
  have h : Injective (b.constr K z) := b.injective_constr_of_linearIndependent hz
  rw [eq] at h
  exact algebraicIndependent_iff_injective_aeval.mpr h

abbrev coordField (K : Type) [Field K] [Algebra K L] (g : I → Lˣ) :=
  IntermediateField.adjoin K (range fun i => (g i : L))

def frameCoord (K : Type) [Field K] [Algebra K L] (g : I → Lˣ) (i : I) : coordField K g :=
  ⟨g i, IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩

variable (k) in
theorem chart_exists (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g)) (d : I → ℤ) :
    ∃ φ : coordField K g →ₐ[K] LaurentSeries k,
      ∀ i, φ (frameCoord K g i) = single (d i) (algebraMap L k (g i)) := by
  let h := D.algebraic_independent hg hi
  let z := D.series_independent k hg hi d
  let e := h.aevalEquivField
  let f := z.aevalEquivField
  refine ⟨(IntermediateField.val _).comp (f.toAlgHom.comp e.symm.toAlgHom), fun i => ?_⟩
  let q := algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) (MvPolynomial.X i)
  have eq : frameCoord K g i = e q :=
    Subtype.ext (by rw [h.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]; rfl)
  change (f (e.symm (frameCoord K g i)) : LaurentSeries k) = _
  rw [eq,e.symm_apply_apply,z.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]

omit [IsScalarTower K L k] in
theorem chart_laurent {f : coordField K g →ₐ[K] LaurentSeries k} {d : I → ℤ}
    (hf : ∀ i, f (frameCoord K g i) = single (d i) (algebraMap L k (g i)))
    (a : I → ℤ) :
    f (∏ i, frameCoord K g i ^ a i) =
      single (∑ i, a i * d i) (algebraMap L k (laurentMon g a)) := by
  rw [map_prod]
  simp only [map_zpow₀, hf, prod_single_zpow, laurentMon, map_prod]

theorem chart_coefficient (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    {f : coordField K g →ₐ[K] LaurentSeries k} {d : I → ℤ}
    (hf : ∀ i, f (frameCoord K g i) = single (d i) (algebraMap L k (g i)))
    {x : coordField K g} (c : (I → ℤ) →₀ K) (he : c.sum (fun a b => b • laurentMon g a) = (x:L))
    (a : I → ℤ) (ha : c a ≠ 0) :
    (f x).coeff (∑ i, a i * d i) ≠ 0 := by
  have hx : x = ∑ b ∈ c.support, c b • ∏ i, frameCoord K g i ^ b i := by
    apply Subtype.ext
    rw [← he]
    change c.sum _ = (coordField K g).val _
    simp only [Finsupp.sum,laurentMon,map_sum,map_smul,map_prod,map_zpow₀]
    rfl
  rw [hx,map_sum]
  simp only [map_smul, chart_laurent hf]
  exact single_sum_nonzero (D.transferred_independent k hg hi)
    (fun b => ∑ i, b i * d i) _ _ _ (Finsupp.mem_support_iff.mpr ha) ha

def sign (b : Bool) (m : ℕ) : ℤ := if b then m else -(m:ℤ)

theorem sign_ne {m : ℕ} (hm : m ≠ 0) (b : Bool) : sign b m ≠ 0 := by cases b <;> simp [sign, hm]

variable (k) in
/-- A simultaneous splitting chart for one coordinate and one choice of sign. -/
theorem splitting_chart [DecidableEq I] [CharZero k] [IsAlgClosed k]
    (np : Crossings.External.NewtonPuiseux k)
    (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (p : Polynomial (coordField K g)) (hp : p.Monic) (hs : p.Separable) (h : I) (b : Bool) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ φ : coordField K g →ₐ[K] LaurentSeries k,
      (∀ i, φ (frameCoord K g i) =
        single (if i = h then sign b m else 0) (algebraMap L k (g i))) ∧
      (p.map φ.toRingHom).Splits := by
  obtain ⟨f,hf⟩ := D.chart_exists k hg hi (fun i => if i = h then sign b 1 else 0)
  obtain ⟨m,hm,e,he,hsp⟩ := ramified_splitting np (p.map f.toRingHom) (hp.map _) hs.map
  let φ : coordField K g →ₐ[K] LaurentSeries k := {
    e.comp f.toRingHom with
    commutes' := by
      intro x
      change e (f (algebraMap _ _ x)) = _
      rw [f.commutes, algebraMap_apply, HahnSeries.C_apply, he, mul_zero] }
  refine ⟨m,hm,φ,?_,?_⟩
  · intro i
    change e (f (frameCoord K g i)) = _
    rw [hf, he]
    cases b <;> by_cases t : i = h <;> simp [sign,t]
  · rw [Polynomial.map_map] at hsp
    exact hsp

end Data
end Crossings.Gap

