module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Crossings.Separation

/-! Atomless products of arbitrary finite arity, Theorem 4.1.
The parameter field K already includes the fixed common parameters.
The projection to one observation is allowed to have uncountable range. -/
@[expose] public section
namespace Crossings
open MeasureTheory Set Filter TopologicalSpace
variable {X K L : Type*} [MeasurableSpace X] [Field K] [Field L] [Algebra K L]

/-- Fubini induction, with different diffuse marginals in every coordinate. -/
theorem diffuse_tuples (P : ∀ n, (Fin n → X) → Prop)
    (hm : ∀ n, MeasurableSet {v | P n v})
    (empty : ∀ v, P 0 v)
    (exc : ∀ (n : ℕ) (v : Fin n → X), P n v →
      {x : X | ¬ P (n+1) (Fin.cons x v)}.Countable)
    (n : ℕ) (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] : ∀ᵐ v ∂Measure.pi μ, P n v := by
  induction n with
  | zero => exact Eventually.of_forall empty
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    let ν : Fin n → Measure X := fun j => μ ((0 : Fin (n+1)).succAbove j)
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) :=
      measurePreserving_piFinSuccAbove μ 0
    let Q := fun p : X × (Fin n → X) => P (n+1) (e.symm p)
    have hq : MeasurableSet {p | Q p} := (hm _).preimage e.symm.measurable
    have hp : ∀ᵐ p ∂(μ 0).prod (Measure.pi ν), Q p := by
      rw [Measure.ae_prod_iff_ae_ae hq]
      apply (Measure.ae_ae_comm (p := fun x v => Q (x,v)) hq).mpr
      filter_upwards [ih ν] with v hv
      have h : ∀ᵐ x ∂μ 0, P (n+1) (Fin.cons x v) :=
        ae_iff.mpr ((exc n v hv).measure_zero (μ 0))
      exact h.mono fun x hx => by
        change P _ (e.symm (x,v))
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero'] using hx
    exact (he.quasiMeasurePreserving.tendsto_ae.eventually hp).mono fun v h =>
      by simpa only [Q, e.symm_apply_apply] using h

/-- Actual algebraic independence over a field after adjoining the earlier
observations. Only the dependence locus in each arity must be measurable. -/
theorem ae_independent (R : Type*) [Field R] [Algebra R L] (f : X → L)
    (hm : ∀ n, MeasurableSet {v : Fin n → X | AlgebraicIndependent R (f ∘ v)})
    (exc : ∀ n (v : Fin n → X),
      {x : X | IsAlgebraic (Algebra.adjoin R (range (f ∘ v))) (f x)}.Countable)
    (n : ℕ) (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, AlgebraicIndependent R (f ∘ v) := by
  apply diffuse_tuples (fun _ v => AlgebraicIndependent R (f ∘ v)) hm
    (fun _ => algebraicIndependent_empty_type)
  intro m v hv
  apply (exc m v).mono
  intro x hx
  by_contra ht
  apply hx
  have h := (hv.option_iff_transcendental (f x)).mpr ht
  have eq : f ∘ (Fin.cons x v : Fin (m+1) → X) =
      (fun o : Option (Fin m) => o.elim (f x) (f ∘ v)) ∘ finSuccEquiv m := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [eq, algebraicIndependent_equiv]
  exact h

/-- Combine monomial separation, a countable cover by classes and Fubini.
The expansion is supplied on each class, not on the entire level set. -/
theorem ae_independent_of_classes {T : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderClosedTopology T] [SecondCountableTopology T] [MeasurableSpace T]
    {I A : Type*} (R : Type*) [Field R] [Algebra R L] (f : T → L)
    (hm : ∀ n, MeasurableSet {v : Fin n → T | AlgebraicIndependent R (f ∘ v)})
    (C : ∀ n, (Fin n → T) → ℕ → Set T)
    (cover : ∀ n v t, IsAlgebraic (Algebra.adjoin R (range (f ∘ v))) (f t) →
      ∃ j, t ∈ C n v j)
    (expansion : ∀ n v j, ∃ E : ClassExpansion (C n v j) I A, E.Survives)
    (n : ℕ) (μ : Fin n → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, AlgebraicIndependent R (f ∘ v) := by
  apply ae_independent R f hm
  intro k v
  have each (j : ℕ) : (C k v j).Countable := by
    obtain ⟨E, h⟩ := expansion k v j
    exact countable_coe_iff.mp (E.countable h)
  exact (countable_iUnion each).mono fun x hx => mem_iUnion.mpr (cover k v x hx)
end Crossings
