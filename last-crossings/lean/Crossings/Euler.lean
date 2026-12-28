module
public import Crossings.Algebra
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Module

/-! The spectral argument of Lemma 3.2. Coefficients can take values in a
larger vector space. They are indexed by rational exponents, extending by
zero away from the actual series lattice. -/
@[expose] public section
namespace Crossings
open Module Set Submodule Function

variable {K V W Z : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- A single family of coefficient maps in a Puiseux expansion at zero. -/
structure Expansion (D : V →ₗ[K] V) (W : Type*) [AddCommGroup W] [Module K W] where
  coeff : ℚ → V →ₗ[K] W
  faithful : ∀ x y, (∀ r, coeff r x = coeff r y) → x = y
  diagonal : ∀ r x, coeff r (D x) = (r:K) • coeff r x

namespace Expansion
variable {D : V →ₗ[K] V} (E : Expansion D W)

/-- Finitely many possible weights via the dual of the cyclic space.
A nonzero coefficient supplies a nonzero eigenfunctional on that space. -/
theorem finite_weights (x : V)
    (h : FiniteDimensional K (span K (range fun n : ℕ => D^[n] x))) :
    {r | E.coeff r x ≠ 0}.Finite := by
  let S := span K (range fun n : ℕ => D^[n] x)
  have hx : x ∈ S := subset_span ⟨0,rfl⟩
  have stable : ∀ z ∈ S, D z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,rfl⟩ := hy
      exact subset_span ⟨n+1, iterate_succ_apply' D n x⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul a _ _ ha => rw [map_smul]; exact S.smul_mem a ha
  let T : Module.End K S := D.restrict stable
  let _ : FiniteDimensional K S := h
  refine Set.Finite.of_injOn (f := fun r : ℚ => (r:K)) ?_ Rat.cast_injective.injOn
    (Module.End.finite_hasEigenvalue T.dualMap)
  intro r hr
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K
    (show E.coeff r x ≠ 0 from hr)
  let g := (f.comp (E.coeff r)).comp S.subtype
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := g)
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    ext y
    change f (E.coeff r (D y.val)) = (r:K) • f (E.coeff r y.val)
    rw [E.diagonal, map_smul]
  · intro hg
    exact hf (show g ⟨x,hx⟩ = 0 by rw [hg]; rfl)

/-- Project without any splitting-field assumptions. Apply D-r and D-s
to reduce the two supports, then recover the vector by subtraction.
The predicate P can encode eigenconditions for earlier variables. -/
theorem split_weights (E : Expansion D W) (B : Submodule K V) (P : V → Prop)
    (closed : ∀ v, P v → ∀ r : ℚ, P (D v - (r:K) • v))
    (finish : ∀ v, P v → ∀ r : ℚ, D v = (r:K) • v → v ∈ B)
    (x : V) (hx : P x) (s : Finset ℚ) (hs : ∀ r, E.coeff r x ≠ 0 → r ∈ s) :
    x ∈ B := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases multi : ∃ u ∈ s, ∃ v ∈ s, u ≠ v
    · obtain ⟨u,hu,v,hv,ne⟩ := multi
      have sub (r : ℚ) (hr : r ∈ s) : D x - (r:K) • x ∈ B := by
        apply ih _ (Finset.erase_ssubset hr) _ (closed x hx r)
        intro a ha
        rw [map_sub, E.diagonal, map_smul] at ha
        exact Finset.mem_erase.mpr ⟨by rintro rfl; simp at ha,
          hs a (by intro he; simp [he] at ha)⟩
      have hz : ((v:K)-(u:K)) • x ∈ B := by
        convert B.sub_mem (sub u hu) (sub v hv) using 1
        module
      have nonzero : (v:K)-(u:K) ≠ 0 :=
        sub_ne_zero.mpr (fun h => ne (Rat.cast_injective h.symm))
      simpa only [inv_smul_smul₀ nonzero] using B.smul_mem ((v:K)-(u:K))⁻¹ hz
    · by_cases empty : ∀ r, E.coeff r x = 0
      · have h0 : x = 0 := E.faithful _ _ (fun r => by rw [empty, map_zero])
        rw [h0]; exact B.zero_mem
      obtain ⟨r,hr⟩ := not_forall.mp empty
      apply finish x hx r
      apply E.faithful
      intro t
      rw [E.diagonal, map_smul]
      by_cases ht : E.coeff t x = 0
      · simp [ht]
      · rw [show t = r from by_contra fun h => multi ⟨t,hs t ht,r,hs r hr,h⟩]
end Expansion

/-- Recover a vector from the Laurent boxes of all its traces. The invariant
space R corresponds to integral elements in the chosen finite-variable field.
The target B need only be a vector subspace. -/
theorem recover_from_boxes {ι : Type*} [Fintype ι]
    (D : ι → V →ₗ[K] V) (E : ∀ i, Expansion (D i) W)
    (comm : ∀ i j x, D i (D j x) = D j (D i x))
    (R B : Submodule K V) (stable : ∀ i x, x ∈ R → D i x ∈ R)
    (T : V →ₗ[K] Z) (inj : Injective T)
    (box : ∀ i x, x ∈ R → ∃ U : Submodule K Z, FiniteDimensional K U ∧
      ∀ n : ℕ, T ((D i)^[n] x) ∈ U)
    (descent : ∀ x ∈ R, (∀ i, ∃ r : ℚ, D i x = (r:K) • x) → x ∈ B) :
    R ≤ B := by
  classical
  let P (s : Finset ι) (x : V) :=
    x ∈ R ∧ ∀ j ∉ s, ∃ r : ℚ, D j x = (r:K) • x
  have aux (s : Finset ι) (x : V) (hx : P s x) : x ∈ B := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact descent x hx.1 (fun i => hx.2 i (by simp))
    | @insert i s hi ih =>
      obtain ⟨U,hU,hbox⟩ := box i x hx.1
      have hfin := finite_span_of_coordinates (fun n : ℕ => (D i)^[n] x) T inj U hbox
      have hf := (E i).finite_weights x hfin
      refine (E i).split_weights B (P (insert i s)) ?_ ?_ x hx hf.toFinset
        (fun r h => hf.mem_toFinset.mpr h)
      · intro v hv r
        refine ⟨R.sub_mem (stable _ _ hv.1) (R.smul_mem _ hv.1), ?_⟩
        intro j hj
        obtain ⟨a,ha⟩ := hv.2 j hj
        refine ⟨a, ?_⟩
        rw [map_sub, comm, map_smul, ha, map_smul]
        module
      · intro v hv r hr
        apply ih v
        refine ⟨hv.1, ?_⟩
        intro j hj
        by_cases h : j = i
        · exact ⟨r, h.symm ▸ hr⟩
        · exact hv.2 j (by simp [h,hj])
  exact fun x hx => aux Finset.univ x ⟨hx, by simp⟩

end Crossings
