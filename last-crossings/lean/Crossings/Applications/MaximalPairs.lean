module
public import Crossings.Applications.Windows

/-! The pair-only maximality assertion of Theorem 4.1. Neither
external input is needed to exclude extra levels. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set MeasureTheory Parameters
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}

/-- It suffices that at least one independence conclusion hold at
some representatives for almost every pair. Take b empty in the
paper. The two implications require no other arities. -/
theorem pair_maximal (W : Window U H J x) (b : Set (A U)) (E : Set ℝ)
    (sub : E ⊆ W.band) (meas : MeasurableSet E) :
    ((∀ (μ : Fin 2 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)],
        ∀ᵐ v ∂Measure.pi μ, (∀ i, v i ∈ E) → W.EitherAtSome b 2 (W.q ∘ v)) →
      (E \ W.G W.RationalHit).Countable) ∧
    ((∀ᵐ v ∂volume.restrict {v : Fin 2 → ℝ | ∀ i, v i ∈ E},
        W.EitherAtSome b 2 (W.q ∘ v)) → volume (E \ W.G W.RationalHit) = 0) := by
  rw [W.survivors_rational]
  let Q : Event := fun k v => k = 2 → W.EitherAtSome b k v
  have dep : W.Dependent W.Shadow Q := by
    intro c d h inside good
    exact W.either_dependent b c d h inside (good rfl)
  constructor
  · intro pairs
    apply W.countable_extra dep sub meas
    intro k μ _ _
    by_cases h : k = 2
    · subst k
      exact (pairs μ).mono fun _ ok mem _ => ok mem
    · exact Eventually.of_forall fun _ _ e => (h e).elim
  · intro pairs
    apply W.null_extra dep sub meas
    intro k
    by_cases h : k = 2
    · subst k
      exact pairs.mono fun _ ok _ => ok
    · exact Eventually.of_forall fun _ e => (h e).elim

end Crossings.Geometry.Window
