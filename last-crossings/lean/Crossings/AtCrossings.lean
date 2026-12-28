module
public import Crossings.Observations
public import Crossings.Slopes

/-! The independence argument in §4.3, from the indicated arithmetic
and measurability inputs. The tower is K ⊆ K(P) ⊆ S ⊆ L. The countable
list P is fixed before sampling. -/
@[expose] public section
namespace Crossings
open MeasureTheory Set Filter TopologicalSpace
variable {T K S L V : Type*} [Field K] [Field S] [Field L]
  [Algebra K S] [Algebra S L]
  [LinearOrder T] [TopologicalSpace T] [OrderClosedTopology T]
  [SecondCountableTopology T] [MeasurableSpace T] [Fintype V]

/-- Combines the unit basis estimate, horizontal weights, class expansions,
Fubini and the changes of both observations. For each class the data are
needed only on its surviving levels. The prefix slope x is already in S. -/
theorem joint_sampling {I A : Type*} {w : V → S → ℝ} {two : V}
    {q : T → ℝ} {x : T → S} (s : T → L) (P : Set S) (hp : P.Countable)
    (inj : Function.Injective q) (nz : ∀ t, x t ≠ 0) (slopes : SlopeData K w two q x)
    (mx : ∀ n, MeasurableSet {v : Fin n → T |
      AlgebraicIndependent (IntermediateField.adjoin K P) (x ∘ v)})
    (ms : ∀ n, MeasurableSet {v : Fin n → T | AlgebraicIndependent S (s ∘ v)})
    (C : ∀ n, (Fin n → T) → ℕ → Set T)
    (cover : ∀ n v t, IsAlgebraic (Algebra.adjoin S (range (s ∘ v))) (s t) →
      ∃ j, t ∈ C n v j)
    (expansion : ∀ n v j, ∃ E : ClassExpansion (C n v j) I A, E.Survives)
    (n : ℕ) (μ : Fin n → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, ∀ (n₀ : S) (a b : Fin n → IntermediateField.adjoin K P),
      (∀ i, a i ≠ 0) →
      let X := fun i => x (v i) * (a i : S)
      let Y := fun i => s (v i) + algebraMap S L (x (v i) * (b i : S))
      AlgebraicIndependent (IntermediateField.adjoin K P)
          (Sum.elim Y (algebraMap S L ∘ X)) ∧
        AlgebraicIndependent S (fun i => (Y i + algebraMap S L n₀) / algebraMap S L (X i)) := by
  exact ae_observations (IntermediateField.adjoin K P) x s nz mx
    (slopes.exceptional inj hp) ms C cover expansion n μ

end Crossings
