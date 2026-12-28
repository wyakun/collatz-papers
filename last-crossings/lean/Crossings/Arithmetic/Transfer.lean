module
public import Crossings.Arithmetic.Fractions
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Independence under embeddings and the unrestricted prime-power extension. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set Submodule


open MvPolynomial in
theorem ai_iff {K A ι : Type*} [Field K] [Field A] [Algebra K A] {x : ι → A} :
    AlgebraicIndependent K x ↔
      LinearIndependent K (fun m : ι →₀ ℕ => m.prod (fun i k => x i ^ k)) := by
  let b := basisMonomials ι K
  let f := (aeval (R := K) x).toLinearMap
  have he : ⇑f ∘ b = fun m => m.prod (fun i k => x i ^ k) := by
    funext m
    simp [f,b,coe_basisMonomials,aeval_monomial]
  rw [algebraicIndependent_iff_injective_aeval,← he,
    linearIndependent_iff_injective_finsuppLinearCombination,
    Finsupp.linearCombination_linear_comp]
  constructor
  · intro h
    exact h.comp (linearIndependent_iff_injective_finsuppLinearCombination.mp b.linearIndependent)
  · intro h a c e
    have u : b.repr a = b.repr c := by
      apply h
      simp only [LinearMap.comp_apply,b.linearCombination_repr]
      exact e
    exact b.repr.injective u

section
variable {A B I : Type*} [Field A] [Field B]

theorem ai_mono {K L : Subfield A} (le : K ≤ L) {z : I → A}
    (h : AlgebraicIndependent L z) : AlgebraicIndependent K z := by
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent] at h ⊢
  exact fun t => li_mono le (h t)

theorem ai_map {K : Subfield A} {z : I → A} (f : A →+* B) :
    AlgebraicIndependent (K.map f) (f ∘ z) ↔ AlgebraicIndependent K z := by
  rw [ai_iff,ai_iff,linearIndependent_iff_finset_linearIndependent,
    linearIndependent_iff_finset_linearIndependent]
  apply forall_congr'
  intro t
  rw [← li_map (K := K) f]
  simp only [Function.comp_def,Finsupp.prod,map_prod,map_pow]

theorem algebraic_map {K : Subfield A} {x : A} (f : A →+* B) :
    IsAlgebraic (K.map f) (f x) ↔ IsAlgebraic K x := by
  rw [← not_iff_not]
  change Transcendental (K.map f) (f x) ↔ Transcendental K x
  rw [← algebraicIndependent_iff_transcendental,
    ← algebraicIndependent_iff_transcendental,← ai_map f]
  have e : f ∘ ![x] = ![f x] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [e]

theorem algebraic_mono {K L : Subfield A} (le : K ≤ L) {x : A}
    (h : IsAlgebraic K x) : IsAlgebraic L x := by
  by_contra e
  apply (show Transcendental K x from ?_) h
  rw [←algebraicIndependent_iff_transcendental]
  exact ai_mono le (algebraicIndependent_iff_transcendental.mpr e)

theorem ai_iff_all {K : Subfield A} {κ : Type*} {k : κ → Subfield A}
    (le : ∀ j, k j ≤ K)
    (bound : ∀ t : Finset A, (∀ a ∈ t, a ∈ K) → ∃ j, ∀ a ∈ t, a ∈ k j)
    {x : I → A} :
    AlgebraicIndependent K x ↔ ∀ j, AlgebraicIndependent (k j) x := by
  classical
  refine ⟨fun h j => ai_mono (le _) h,?_⟩
  intro h
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent]
  intro t
  apply li_subfield.mpr
  intro a ha e
  obtain ⟨j,hj⟩ := bound (Finset.univ.image a) (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact ha i)
  exact li_subfield.mp (linearIndependent_iff_finset_linearIndependent.mp (ai_iff.mp (h j)) t) a (fun i => hj _ (Finset.mem_image_of_mem a (Finset.mem_univ i))) e
end

namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)
variable {I : Type*} {z : I → s.L}

theorem ai_wide (input : Schlickewei) (P : Finset Pr) :
    AlgebraicIndependent (s.wide P) (fun i => (z i).val) ↔
      AlgebraicIndependent (s.BP P) z := by
  have step : AlgebraicIndependent (s.BPQ P) (fun i => (z i).val) ↔
      AlgebraicIndependent (s.BP P) z :=
    ai_map (K := (s.BP P).toSubfield) (z := z) s.L.subtype
  rw [← step]
  refine ⟨ai_mono (s.BPQ_wide P),?_⟩
  rw [ai_iff,ai_iff,linearIndependent_iff_finset_linearIndependent,
    linearIndependent_iff_finset_linearIndependent]
  intro h t
  apply s.li_wide input (h t)
  intro i
  exact s.L.prod_mem fun j _ => s.L.pow_mem (z j).property _

theorem ai_wideAll (input : Schlickewei) :
    AlgebraicIndependent s.wideAll (fun i => (z i).val) ↔
      AlgebraicIndependent s.B z := by
  have step : AlgebraicIndependent s.BQ (fun i => (z i).val) ↔
      AlgebraicIndependent s.B z :=
    ai_map (K := s.B.toSubfield) (z := z) s.L.subtype
  rw [← step]
  refine ⟨ai_mono s.BQ_wideAll,?_⟩
  rw [ai_iff,ai_iff,linearIndependent_iff_finset_linearIndependent,
    linearIndependent_iff_finset_linearIndependent]
  intro h t
  apply s.li_wideAll input (h t)
  intro i
  exact s.L.prod_mem fun j _ => s.L.pow_mem (z j).property _

theorem ai_all :
    AlgebraicIndependent s.wideAll (fun i => (z i).val) ↔
      ∀ P, AlgebraicIndependent (s.wide P) (fun i => (z i).val) := by
  classical
  apply ai_iff_all s.wide_le
  intro t ht
  choose! f hf using fun x hx => s.wideAll_iff.mp (ht x hx)
  exact ⟨t.biUnion f,fun x hx => s.wide_mono
    (Finset.subset_biUnion_of_mem f hx) (hf _ hx)⟩


theorem singleton_map (x : s.L) :
    ![x.val] = (fun i : Fin 1 => (![x] i).val) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem algebraic_wide (input : Schlickewei) (P : Finset Pr) {x : s.L} :
    IsAlgebraic (s.wide P) x.val ↔ IsAlgebraic (s.BP P) x := by
  rw [← not_iff_not]
  change Transcendental (s.wide P) x.val ↔ Transcendental (s.BP P) x
  rw [← algebraicIndependent_iff_transcendental,← algebraicIndependent_iff_transcendental]
  rw [s.singleton_map]
  exact s.ai_wide (z := ![x]) input P

theorem algebraic_wideAll (input : Schlickewei) {x : s.L} :
    IsAlgebraic s.wideAll x.val ↔ IsAlgebraic s.B x := by
  rw [← not_iff_not]
  change Transcendental s.wideAll x.val ↔ Transcendental s.B x
  rw [← algebraicIndependent_iff_transcendental,← algebraicIndependent_iff_transcendental]
  rw [s.singleton_map]
  exact s.ai_wideAll (z := ![x]) input

/-- Lemma 2.3. One may add any prescribed finite list, in particular
the primes 2 and 3, to the list obtained from the algebraic equation. -/
theorem unrestricted (input : Schlickewei) (R : Finset Pr) {x : s.L} :
    IsAlgebraic s.wideAll x.val ↔ ∃ P, R ⊆ P ∧ IsAlgebraic (s.BP P) x := by
  constructor
  · intro h
    by_contra! a
    refine (show Transcendental s.wideAll x.val from ?_) h
    rw [←algebraicIndependent_iff_transcendental,s.singleton_map]
    apply (s.ai_all (z := ![x])).mpr
    intro P
    apply ai_mono (s.wide_mono (R := R ∪ P) Finset.subset_union_right)
    rw [s.ai_wide input,algebraicIndependent_iff_transcendental]
    exact a (R ∪ P) Finset.subset_union_left
  · rintro ⟨P,_,h⟩
    exact algebraic_mono (s.wide_le P) ((s.algebraic_wide input P).mpr h)

end Scale
end Crossings.Arithmetic
