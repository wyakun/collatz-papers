module
public import Crossings.Gap.TraceModel

/-! Extension of the Euler operators to the local branches, including
the coefficient-field operators for the other directions. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open HahnSeries Series
attribute [local instance high] HahnSeries.instAlgebra
variable {I k : Type} [DecidableEq I] [Field k] [Algebra K k] [Algebra L k] [IsScalarTower K L k]
  {g : I → Lˣ} {E : IntermediateField (coordField K g) L}

omit [DecidableEq I] in
theorem mem_coord_adjoin (c : coordField K g) :
    c ∈ IntermediateField.adjoin K (range (frameCoord K g)) := by
  let F := coordField K g
  let A := IntermediateField.adjoin K (range (frameCoord K g))
  have sub : F ≤ A.map F.val := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨frameCoord K g i,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := sub c.property
  exact (show y = c from Subtype.ext he) ▸ hy

omit [DecidableEq I] in
theorem mem_coord_image (E : IntermediateField (coordField K g) L) (c : coordField K g) :
    algebraMap (coordField K g) E c ∈ IntermediateField.adjoin K
      (range fun j => algebraMap (coordField K g) E (frameCoord K g j)) := by
  let f := IsScalarTower.toAlgHom K (coordField K g) E
  have h : f c ∈ (IntermediateField.adjoin K (range (frameCoord K g))).map f :=
    ⟨c,mem_coord_adjoin _,rfl⟩
  rw [IntermediateField.adjoin_map,← range_comp] at h
  exact h

variable [Fintype I] [CharZero K] [CharZero k]

theorem chart_operator (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    {φ : coordField K g →ₐ[K] LaurentSeries k} {h : I} {d : ℤ} (hd : d ≠ 0)
    (hφ : ∀ j, φ (frameCoord K g j) =
      single (if j = h then d else 0) (algebraMap L k (g j))) (i : I) :
    ∃ Θ : Derivation K (LaurentSeries k) (LaurentSeries k),
      (∀ j, Θ (φ (frameCoord K g j)) = if j = i then φ (frameCoord K g j) else 0) ∧
      (∀ (x : LaurentSeries k) (n : ℤ), x.coeff n = 0 → (Θ x).coeff n = 0) ∧
      (i = h → ∀ (x : LaurentSeries k) (n : ℤ),
        (Θ x).coeff n = ((n:k)/(d:k)) * x.coeff n) := by
  by_cases hit : i = h
  · subst i
    have hn : (d:k) ≠ 0 := by exact_mod_cast hd
    refine ⟨twist 0 (d:k)⁻¹,?_,?_,?_⟩
    · intro j
      by_cases hj : j = h <;> simp [hφ,twist_single,hj,hn]
    · intro x n hz
      simp [coeff_twist,hz]
    · intro _ x n
      simp [coeff_twist,div_eq_mul_inv]
  let f := IsScalarTower.toAlgHom K L k
  have ha := (D.algebraic_independent hg hi).map (f := f) f.injective.injOn
  obtain ⟨δ,hδ⟩ := euler_exists ha (fun j => if j = i then 1 else 0)
  refine ⟨twist δ 0,?_,?_,fun he => (hit he).elim⟩
  · intro j
    have he : δ (algebraMap L k (g j)) =
        if j = i then algebraMap L k (g j) else 0 := by
      change δ ((f ∘ fun j => (g j:L)) j) = _
      rw [hδ]
      split
      · exact one_smul _ _
      · exact zero_smul _ _
    rw [hφ,twist_single,he]
    by_cases hji : j = i <;> simp [hji]
  · intro x n hz
    simp [coeff_twist,hz]

omit [Fintype I] in
theorem chart_transport {M : Type} [Field M] [Algebra K M] [FiniteDimensional (coordField K g) E]
    [Algebra (coordField K g) M]
    [IsScalarTower K (coordField K g) M]
    (ψ : E →ₐ[coordField K g] M) (i : I)
    (Δ : Derivation K E E) (Θ : Derivation K M M)
    (hΔ : ∀ j, Δ (algebraMap (coordField K g) E (frameCoord K g j)) =
      if j = i then algebraMap (coordField K g) E (frameCoord K g j) else 0)
    (hΘ : ∀ j, Θ (algebraMap (coordField K g) M (frameCoord K g j)) =
      if j = i then algebraMap (coordField K g) M (frameCoord K g j) else 0)
    (x : E) : ψ (Δ x) = Θ (ψ x) := by
  apply diff_transport Δ Θ ψ _ (Algebra.IsAlgebraic.isAlgebraic x)
  intro c
  rw [← ψ.commutes]
  refine diff_on_adjoin Δ Θ (ψ.restrictScalars K) ?_ (mem_coord_image E c)
  rintro _ ⟨j,rfl⟩
  by_cases he : j = i <;> simp [hΔ,hΘ,he]

omit [Fintype I] in
theorem lift_chart {M : Type} [Field M] [Algebra K M] (p : PowerBasis (coordField K g) E)
    (Δ : I → Derivation K E E)
    (hΔ : ∀ i j, Δ i (algebraMap (coordField K g) E (frameCoord K g j)) =
      if j = i then algebraMap (coordField K g) E (frameCoord K g j) else 0)
    (φ : coordField K g →ₐ[K] M) (hs : ((minpoly (coordField K g) p.gen).map φ.toRingHom).Splits)
    (Θ : I → Derivation K M M)
    (hΘ : ∀ i j, Θ i (φ (frameCoord K g j)) = if j = i then φ (frameCoord K g j) else 0) :
    ∃ ψ : Fin p.dim → E →ₐ[K] M,
      (∀ x, φ (Algebra.trace (coordField K g) E x) = ∑ s, ψ s x) ∧
      ∀ i s x, ψ s (Δ i x) = Θ i (ψ s x) := by
  let _ : Algebra (coordField K g) M := φ.toRingHom.toAlgebra
  let _ : IsScalarTower K (coordField K g) M :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let _ : FiniteDimensional (coordField K g) E := p.finite
  obtain ⟨f,hf⟩ := split_traces (M := M) p hs
  exact ⟨fun s => (f s).restrictScalars K,hf,
    fun i s x => chart_transport (f s) i (Δ i) (Θ i) (hΔ i) (hΘ i) x⟩

structure Branch (k : Type) [Field k] [Algebra K k] (p : PowerBasis (coordField K g) E)
    (Δ : I → Derivation K E E) (h : I) (b : Bool) where
  m : ℕ
  hm : m ≠ 0
  f : Fin p.dim → E →ₐ[K] LaurentSeries k
  support : ∀ i s x n, (f s x).coeff n = 0 → (f s (Δ i x)).coeff n = 0
  diagonal : ∀ s x n, (f s (Δ h x)).coeff n = ((n:k)/(sign b m:k)) * (f s x).coeff n
  witness : ∀ (x y : E) (c : (I → ℤ) →₀ K),
    c.sum (fun a u => u • laurentMon g a) = (Algebra.trace (coordField K g) E (x*y) : L) →
    ∀ a, c a ≠ 0 → ∃ s i j, (f s x).coeff i ≠ 0 ∧ (f s y).coeff j ≠ 0 ∧ i+j = a h * sign b m

theorem branches [IsAlgClosed k] (np : Crossings.External.NewtonPuiseux k)
    (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (p : PowerBasis (coordField K g) E)
    (Δ : I → Derivation K E E)
    (hΔ : ∀ i j, Δ i (algebraMap (coordField K g) E (frameCoord K g j)) =
      if j = i then algebraMap (coordField K g) E (frameCoord K g j) else 0)
    (h : I) (b : Bool) : Nonempty (Branch k p Δ h b) := by
  have hint := p.isIntegral_gen
  obtain ⟨m,hm,φ,hφ,hs⟩ := D.splitting_chart k np hg hi _
    (minpoly.monic hint) (minpoly.irreducible hint).separable h b
  choose Θ hΘ hsup hd using D.chart_operator hg hi (sign_ne hm b) hφ
  obtain ⟨f,hf,hmap⟩ := lift_chart p Δ hΔ φ hs Θ hΘ
  refine ⟨⟨m,hm,f,?_,?_,?_⟩⟩
  · intro i s x n h0
    rw [hmap]
    exact hsup i _ _ h0
  · intro s x n
    rw [hmap]
    exact hd h rfl _ _
  intro x y c he a ha
  have hn := D.chart_coefficient hg hi hφ c he a ha
  have heq : (∑ i, a i * (if i = h then sign b m else 0)) = a h * sign b m := by
    simp [mul_ite]
  rw [hf,heq,coeff_sum] at hn
  obtain ⟨s,_,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [map_mul] at hh
  exact ⟨s,coeff_mul_witness hh⟩

end Data
end Crossings.Gap

