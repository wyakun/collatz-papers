module
public import Crossings.Sampling
public import Mathlib.Tactic.Ring

/-! Conversion from horizontal and intercept independence to the two
observations, simultaneously for all allowed changes of representatives.
Use R = K(parameters), S = the unrestricted prime-power field with the
parameters and the initial state adjoined, and L = the ambient field. -/
@[expose] public section
namespace Crossings
open MeasureTheory Set Filter TopologicalSpace MvPolynomial
variable {ι R S L : Type*} [Field R] [Field S] [Field L] [Algebra R S]

/-- Each variable can undergo its own affine change over the base field.
Substitution has a left inverse, even for an infinite family. -/
theorem affine_independent {x : ι → S} (hx : AlgebraicIndependent R x)
    (a b : ι → R) (ha : ∀ i, a i ≠ 0) :
    AlgebraicIndependent R (fun i => x i * algebraMap R S (a i) + algebraMap R S (b i)) := by
  let f : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun i => X i * C (a i) + C (b i)
  let g : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
    aeval fun i => (X i - C (b i)) * C (a i)⁻¹
  have inv : g.comp f = AlgHom.id R _ := by
    ext i : 1
    have unit : C ((a i)⁻¹) * C (a i) = (1 : MvPolynomial ι R) := by
      rw [← map_mul, inv_mul_cancel₀ (ha i), map_one]
    simp [g,f,mul_assoc,unit]
  have hf : Function.Injective f := by
    intro p q h
    have t : (g.comp f) p = (g.comp f) q := congrArg g h
    rw [inv] at t
    exact t
  have eq : (aeval (R := R) x).comp f =
      aeval (R := R) (fun i => x i * algebraMap R S (a i) + algebraMap R S (b i)) := by
    ext i
    simp [f]
  rw [algebraicIndependent_iff_injective_aeval, ← eq]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hf

variable [Algebra S L] [Algebra R L] [IsScalarTower R S L]

/-- At the new dates the prefix pairs are (X,Y), and the corresponding
states are (Y + n₀) / X. The coordinates indexed by the two summands
of the disjoint union form a single independent family over R. -/
theorem observations {x : ι → S} {s : ι → L}
    (hx : AlgebraicIndependent R x) (hs : AlgebraicIndependent S s)
    (nz : ∀ i, x i ≠ 0) (n₀ : S) (a b : ι → R) (ha : ∀ i, a i ≠ 0) :
    let X := fun i => x i * algebraMap R S (a i)
    let Y := fun i => s i + algebraMap S L (x i * algebraMap R S (b i))
    AlgebraicIndependent R (Sum.elim Y (algebraMap S L ∘ X)) ∧
      AlgebraicIndependent S (fun i => (Y i + algebraMap S L n₀) / algebraMap S L (X i)) := by
  intro X Y
  have ex : AlgebraicIndependent R X := by
    simpa [X] using affine_independent hx a (fun _ => 0) ha
  have ey : AlgebraicIndependent S Y := by
    simpa [Y] using affine_independent hs (fun _ => 1)
      (fun i => x i * algebraMap R S (b i)) (fun _ => one_ne_zero)
  have ne (i) : X i ≠ 0 := mul_ne_zero (nz i) ((map_ne_zero (algebraMap R S)).mpr (ha i))
  refine ⟨ex.sumElim_comp ey, ?_⟩
  simpa [map_mul,div_eq_mul_inv,add_mul] using
    affine_independent ey (fun i => (X i)⁻¹) (fun i => n₀ * (X i)⁻¹)
      (fun i => inv_ne_zero (ne i))

/-- The measure-theoretic conclusion of Theorem 4.1 from the class data.
The almost-everywhere quantifier precedes all the coordinate changes. -/
theorem ae_observations {T : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderClosedTopology T] [SecondCountableTopology T] [MeasurableSpace T]
    {I A : Type*} (R : Type*) [Field R] [Algebra R S] [Algebra R L]
    [IsScalarTower R S L] (x : T → S) (s : T → L) (nz : ∀ t, x t ≠ 0)
    (mx : ∀ n, MeasurableSet {v : Fin n → T | AlgebraicIndependent R (x ∘ v)})
    (exc : ∀ n (v : Fin n → T),
      {t : T | IsAlgebraic (Algebra.adjoin R (range (x ∘ v))) (x t)}.Countable)
    (ms : ∀ n, MeasurableSet {v : Fin n → T | AlgebraicIndependent S (s ∘ v)})
    (C : ∀ n, (Fin n → T) → ℕ → Set T)
    (cover : ∀ n v t, IsAlgebraic (Algebra.adjoin S (range (s ∘ v))) (s t) →
      ∃ j, t ∈ C n v j)
    (expansion : ∀ n v j, ∃ E : ClassExpansion (C n v j) I A, E.Survives)
    (n : ℕ) (μ : Fin n → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, ∀ (n₀ : S) (a b : Fin n → R), (∀ i, a i ≠ 0) →
      let X := fun i => x (v i) * algebraMap R S (a i)
      let Y := fun i => s (v i) + algebraMap S L (x (v i) * algebraMap R S (b i))
      AlgebraicIndependent R (Sum.elim Y (algebraMap S L ∘ X)) ∧
        AlgebraicIndependent S (fun i => (Y i + algebraMap S L n₀) / algebraMap S L (X i)) := by
  filter_upwards [ae_independent R x mx exc n μ,
    ae_independent_of_classes S s ms C cover expansion n μ] with v hx hs
  exact observations hx hs (fun i => nz (v i))

end Crossings
