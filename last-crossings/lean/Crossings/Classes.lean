module

public import Mathlib.Topology.Bases
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! The separation and countability steps of Lemma 4.2. -/
public section
namespace Crossings
open TopologicalSpace Set Filter
open scoped Topology

section Separation

/-- A finite set of candidates, each detected by some negative valuation,
cannot all the way down to zero satisfy a common error bound.
The detecting place is allowed to depend on the candidate. -/
theorem finite_separation {A V : Type*} (s : Finset A) (w : V → A → ℝ)
    (h : ∀ a ∈ s, ∃ v, w v a < 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ s, ∃ v, w v a < -η := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨η, hη, hs⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨min η (-w v a / 2), lt_min hη (by linarith), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨v, by linarith [min_le_right η (-w v x / 2)]⟩
    obtain ⟨u, hu⟩ := hs x hx
    exact ⟨u, by linarith [min_le_left η (-w v a / 2)]⟩
end Separation

section Classes
variable {X A : Type*} [TopologicalSpace X]

/-- Closed fiber at the least field. In the paper the reference point
is reset to the class whose closedness is to be proved. -/
theorem closed_least_fiber [PartialOrder A] [OrderBot A] (E : X → A)
    (hl : ∀ t, ∀ᶠ u in 𝓝 t, E t ≤ E u) :
    IsClosed {t | E t = ⊥} := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨y, hy, hle⟩ := (hx.and_eventually (hl x)).exists
  change E y = ⊥ at hy
  exact bot_unique (hy ▸ hle : E x ≤ ⊥)

private theorem countable_open_fibers [SeparableSpace X] (q : X → A)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, q y = q x) :
    (range q).Countable := by
  let f : A → Set X := fun a => {x | q x = a}
  have disj : (range q).PairwiseDisjoint f := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj))
  apply disj.countable_of_isOpen
  · intro a _
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change q x = a at hx
    exact (hl x).mono fun y hy => hy.trans hx
  · rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩

/-- On each degree stratum, nearby inclusion and equal degree give
equality. A further locally constant splitting there has countable image. -/
theorem countable_strata [SecondCountableTopology X] [PartialOrder A]
    {B : Type*} (E : X → A) (deg : A → ℕ) (q : X → B)
    (he : ∀ a b, a ≤ b → deg a = deg b → a = b)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, E x ≤ E y)
    (hq : ∀ x, ∀ᶠ y in 𝓝 x, E x = E y → q y = q x) :
    (range q).Countable := by
  let S (n : ℕ) := {x | deg (E x) = n}
  let r (n : ℕ) : S n → B := fun x => q x.val
  have h : ∀ n, (range (r n)).Countable := by
    intro n
    apply countable_open_fibers
    intro x
    have c : Continuous (fun z : S n => z.val) := continuous_subtype_val
    have hu := (c.tendsto x).eventually ((hl x.val).and (hq x.val))
    exact hu.mono fun y hy => hy.2 (he _ _ hy.1 (x.property.trans y.property.symm))
  apply (Set.countable_iUnion h).mono
  rintro _ ⟨x,rfl⟩
  exact mem_iUnion.mpr ⟨deg (E x), ⟨⟨x,rfl⟩,rfl⟩⟩
end Classes
end Crossings
