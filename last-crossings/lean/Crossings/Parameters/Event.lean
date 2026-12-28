module
public import Crossings.Parameters.Classes
public import Crossings.Observations

/-! Joint independence as a Borel event with countably many exceptional classes. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


/-- Restriction of scalars after adjoining the previous observations. -/
theorem adjoin_alg {E : Type*} [Field E] {F : Subfield E}
    {b r : Set E} {z : E} (h : IsAlgebraic (Algebra.adjoin (enlarge F b) r) z) :
    IsAlgebraic (enlarge F (b ∪ r)) z := by
  let G := enlarge F (b ∪ r)
  have k : enlarge F b ≤ G := enlarge_mono le_rfl subset_union_left
  let S : Subalgebra (enlarge F b) E :=
    { G.toSubring with algebraMap_mem' := fun x => k x.property }
  have m : Algebra.adjoin (enlarge F b) r ≤ S :=
    Algebra.adjoin_le fun _ hx => param F (Or.inr hx : _ ∈ b ∪ r)
  exact IsAlgebraic.tower_top_of_subalgebra_le m h

theorem exceptional_step {E : Type*} [Field E] {F : Subfield E} {b : Set E}
    {f : ℝ → E} {k : ℕ} {v : Fin k → ℝ} {t : ℝ}
    (hv : AlgebraicIndependent (enlarge F b) (f ∘ v))
    (h : ¬ AlgebraicIndependent (enlarge F b) (f ∘ (Fin.cons t v : Fin (k+1) → ℝ))) :
    IsAlgebraic (enlarge F (b ∪ range (f ∘ v))) (f t) := by
  apply adjoin_alg
  by_contra ht
  apply h
  have eq : f ∘ (Fin.cons t v : Fin (k+1) → ℝ) =
      (fun o : Option (Fin k) => o.elim (f t) (f ∘ v)) ∘ finSuccEquiv k := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [eq,algebraicIndependent_equiv]
  exact (hv.option_iff_transcendental _).mpr ht

/-- Adjoining arbitrary parameters, resp. also the initial state. -/
def smallField (b : Set (A U)) := enlarge (tiny W.scale) b
def coeffField (b : Set (A U)) := enlarge (wideC W.scale) (insert (W.embed (W.N 0)) b)

def event (b : Set (A U)) : Event := fun _ v =>
  AlgebraicIndependent (W.smallField b) (W.horizontal ∘ v) ∧
  AlgebraicIndependent (W.coeffField b) (W.vertical ∘ v)

variable {b : Set (A U)}

theorem bad_fsigma (hb : b.Countable) : BadFsigma (W.event b) W.T := by
  intro k
  obtain ⟨D,cD,eD⟩ := W.horizontal_controlled.fsigma W.cofinal (tiny_tame W.scale) hb k
  obtain ⟨E,cE,eE⟩ := W.vertical_controlled.fsigma W.cofinal (wide_tame W.scale)
    (hb.insert (W.embed (W.N 0))) k
  refine ⟨fun n => D n ∪ E n,fun n => (cD n).union (cE n),?_⟩
  rw [iUnion_union_distrib,← eD,← eE]
  ext v
  simp only [mem_union,mem_ofPred_eq,event,smallField,coeffField]
  tauto

theorem event_data (input : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k) (hb : b.Countable) :
    EventData W.T W.BClass (W.event b) := by
  refine ⟨fun _ => ⟨algebraicIndependent_empty_type,algebraicIndependent_empty_type⟩,
    W.bad_fsigma hb,?_⟩
  intro k v _ hv
  refine W.cover_classes input (fun _ h => h.1) ?_
  have X := W.exceptional_slopes (hb.union (countable_range (W.horizontal ∘ v)))
  have Y := W.exceptional_intercepts input np ((hb.insert (W.embed (W.N 0))).union
    (countable_range (W.vertical ∘ v)))
  apply ((X.image (timeClass W.T W.BClass)).union Y).mono
  rintro _ ⟨t,⟨ht,h⟩,rfl⟩
  rcases not_and_or.mp h with hx | hy
  · exact Or.inl ⟨t,⟨ht,exceptional_step hv.1 hx⟩,rfl⟩
  · exact Or.inr ⟨t,⟨ht,exceptional_step hv.2 hy⟩,rfl⟩

end Crossings.Geometry.Window
