module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Encodable

/-! Horizontal exceptional sets in §4.3. The dates are recovered from
the two-adic value. The input on rationally independent dates is the
monomial independence property used in the paper. -/
@[expose] public section
namespace Crossings
open Set Algebra Cardinal
open scoped Cardinal
variable {T K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An independent family algebraic over countably many common parameters
must itself be countable, even for an uncountable ground field. -/
theorem countable_independent {P : Set L} (hp : P.Countable)
    {y : T → L} (hy : AlgebraicIndependent K y)
    (alg : ∀ i, IsAlgebraic (adjoin K P) (y i)) : Countable T := by
  let M := AlgebraicIndependent.matroid K L
  have indep : M.Indep (range y) :=
    hy.to_subtype_range
  have sub : range y ⊆ M.closure P := by
    rw [show M = AlgebraicIndependent.matroid K L from rfl,
      AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact alg i
  have h := indep.cardinalMk_le_cRk_of_subset sub
  rw [Matroid.cRk_closure] at h
  have hc : (range y).Countable := le_aleph0_iff_set_countable.mp
    ((h.trans (M.cRk_le_cardinalMk P)).trans (le_aleph0_iff_set_countable.mpr hp))
  exact countable_univ_iff.mp (countable_of_injective_of_countable_image
    hy.injective.injOn (by simpa using hc))

/-- In a family x(t) where rationally independent dates give independent
coordinates, countably many common parameters can account for at most
countably many dates. The exceptional set need not be measurable. -/
theorem horizontal_countable {P : Set L} (hp : P.Countable)
    (q : T → ℝ) (inj : Function.Injective q) (x : T → L)
    (ind : ∀ (I : Set T), LinearIndepOn ℚ q I →
      AlgebraicIndependent K (fun i : I => x i)) :
    {t | IsAlgebraic (adjoin K P) (x t)}.Countable := by
  let D := {t | IsAlgebraic (adjoin K P) (x t)}
  let f := fun t : D => q t
  obtain ⟨B,li,sp⟩ := exists_maximal_linearIndepOn ℚ f
  have ii : LinearIndepOn ℚ q (Subtype.val '' B) := by
    exact li.image_of_comp (Subtype.val : D → T) q
  have cnt : Countable (Subtype.val '' B) := countable_independent hp (ind _ ii) (by
    rintro ⟨_,i,_,rfl⟩
    exact i.property)
  have cb : B.Countable :=
    countable_of_injective_of_countable_image Subtype.val_injective.injOn
      (countable_coe_iff.mp cnt)
  let g := fun i : B => f i
  let V := Submodule.span ℚ (range g)
  have eq : f '' B = range g := by rw [← image_eq_range]
  have all (t : D) : f t ∈ V := by
    by_cases h : t ∈ B
    · exact Submodule.subset_span ⟨⟨t,h⟩,rfl⟩
    obtain ⟨a,ha,hval⟩ := sp t h
    rw [eq] at hval
    exact (Submodule.smul_mem_iff _ ha).mp hval
  have : Countable B := countable_coe_iff.mpr cb
  have : Countable V := inferInstanceAs (Countable (Submodule.span ℚ (range g)))
  exact countable_coe_iff.mp (Function.Injective.countable
    (f := fun i : D => (⟨f i,all i⟩ : V))
    (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))))

/-- Adjoining the parameters as a field and then a finite prefix of
observations as an algebra is covered by a single countable list. -/
theorem horizontal_after_prefix (K : Type*) [Field K] [Algebra K L]
    {P : Set L} (hp : P.Countable)
    (q : T → ℝ) (inj : Function.Injective q) (x : T → L)
    (ind : ∀ (I : Set T), LinearIndepOn ℚ q I →
      AlgebraicIndependent K (fun i : I => x i)) (n : ℕ) (v : Fin n → T) :
    {t | IsAlgebraic (adjoin (IntermediateField.adjoin K P) (range (x ∘ v))) (x t)}.Countable := by
  apply (horizontal_countable (hp.union (countable_range (x ∘ v))) q inj x ind).mono
  intro t ht
  change IsAlgebraic (adjoin K (P ∪ range (x ∘ v))) (x t)
  rw [← IntermediateField.isAlgebraic_adjoin_iff,
    ← IntermediateField.adjoin_adjoin_left]
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr ht

end Crossings
