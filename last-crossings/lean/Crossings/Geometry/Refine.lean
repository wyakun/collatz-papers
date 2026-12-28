module
public import Crossings.Geometry.Diffuse
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Data.Fintype.Vector

/-! Finite simultaneous refinements for the Cantor construction. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


variable {μ : Measure ℝ} {A : Set ℝ} {T : ℝ} {C : ℝ → ℝ → Prop}
  {P : Event} {f : ℝ → ℝ}

/-- Select at points of support in prescribed positive compact pieces.
The null sets to avoid may depend on the already selected tuple. -/
theorem core_event (event : EventData T C P) (map : MapsTo f A (Icc 0 T))
    (null : ClassesNull A f C μ) (k : ℕ) (K : Fin k → Cell μ A) :
    ∃ v, (∀ i, (K i).Core (v i)) ∧ P k (f ∘ v) := by
  induction k with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,event.empty _⟩
  | succ k ih =>
    obtain ⟨v,hv,good⟩ := ih (fun i => K i.succ)
    have h := null _ (event.exc k (f ∘ v) (fun i => map ((K i.succ).inside (hv i).1)) good)
    obtain ⟨t,ht,ok⟩ := (K 0).exists_core h
    refine ⟨Fin.cons t v,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht
      · simpa using hv j
    · rw [cons_comp]
      by_contra hn
      exact ok ⟨⟨map ((K 0).inside ht.1),hn⟩,(K 0).inside ht.1⟩

abbrev Tests := ∀ k : ℕ, ℕ → (Fin k → ℝ) → Prop

/-- Every list of cells contains a product on which the indicated
test is avoided locally. -/
def Avoidable (μ : Measure ℝ) (A : Set ℝ) (B : Tests) : Prop :=
  ∀ k m, ∀ U : Fin k → Cell μ A, ∃ v, (∀ i, (U i).Core (v i)) ∧
    ∀ᶠ w in 𝓝 v, B k m w

theorem avoidable_tests (event : EventData T C P) (map : MapsTo f A (Icc 0 T))
    (cont : ∀ x ∈ A, ContinuousAt f x) (null : ClassesNull A f C μ) :
    ∃ B : Tests, Avoidable μ A B ∧ ∀ k (v : Fin k → ℝ), (∀ i, v i ∈ A) →
      (∀ m, B k m v) → P k (f ∘ v) := by
  choose D closed bad using event.bad
  let B : Tests := fun k m v => f ∘ v ∉ D k m
  refine ⟨B,?_,?_⟩
  · intro k m U
    obtain ⟨v,hv,good⟩ := core_event event map null k U
    have avoids : f ∘ v ∉ D k m := by
      intro h
      have hb : f ∘ v ∈ ⋃ j, D k j := mem_iUnion.mpr ⟨m,h⟩
      rw [← bad] at hb
      exact hb.2 good
    have c : ContinuousAt (fun w : Fin k → ℝ => f ∘ w) v := by
      apply continuousAt_pi.mpr
      intro i
      exact (cont _ ((U i).inside (hv i).1)).comp (f := fun w : Fin k → ℝ => w i) (x := v) (continuous_apply i).continuousAt
    exact ⟨v,hv,c ((closed k m).isOpen_compl.mem_nhds avoids)⟩
  · intro k v hv h
    by_contra hn
    have hm : f ∘ v ∈ {w : Fin k → ℝ | (∀ i, w i ∈ Icc 0 T) ∧ ¬ P k w} :=
      ⟨fun i => map (hv i),hn⟩
    rw [bad] at hm
    obtain ⟨n,u⟩ := mem_iUnion.mp hm
    exact h n u

variable {B : Tests} {I : Type}

/-- One condition on an ordered selection of distinct coordinates. -/
def Avoids (B : Tests) (U : I → Cell μ A) (k m : ℕ) (e : Fin k ↪ I) : Prop :=
  ∀ v, (∀ i, v i ∈ (U (e i)).carrier) → B k m v

theorem Avoids.shrink {U V : I → Cell μ A} {k m : ℕ} {e : Fin k ↪ I}
    (h : Avoids B U k m e) (le : V ≤ U) : Avoids B V k m e := by
  intro v hv
  exact h v (fun i => le (e i) (hv i))

theorem refine_one (avoid : Avoidable μ A B) (U : I → Cell μ A)
    (k m : ℕ) (e : Fin k ↪ I) :
    ∃ V ≤ U, Avoids B V k m e := by
  obtain ⟨v,core,good⟩ := avoid k m (U ∘ e)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp good
  let V (i : Fin k) := (U (e i)).part (core i) (half_pos hr)
  let W := Function.extend e V U
  have eq (i) : W (e i) = V i := e.injective.extend_apply V U i
  refine ⟨W,?_,?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [eq]
      exact (U (e i)).part_le _ _
    · rw [show W j = U j from extend_apply' V U j h]
  · intro w hw
    apply ball
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    intro i
    have hi := hw i
    rw [eq] at hi
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hi.1) (half_lt_self hr)

theorem finite_refine {J : Type} [Finite J] {X : Type} [Preorder X] (Q : J → X → Prop)
    (mono : ∀ j U V, Q j U → V ≤ U → Q j V)
    (one : ∀ j U, ∃ V ≤ U, Q j V) (U : X) : ∃ V ≤ U, ∀ j, Q j V := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ F : Finset J, ∃ V ≤ U, ∀ j ∈ F, Q j V by
    simpa using this Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp⟩
  | @insert j F _ ih =>
    obtain ⟨V,hV,m⟩ := ih
    obtain ⟨W,hW,r⟩ := one j V
    refine ⟨W,hW.trans hV,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · exact r
    · exact mono _ _ _ (m x old) hW

def AvoidsThrough (B : Tests) (U : I → Cell μ A) (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ m ≤ n, ∀ e : Fin k ↪ I, Avoids B U k m e

theorem refine_all [Finite I] (avoid : Avoidable μ A B) (n : ℕ) (U : I → Cell μ A) :
    ∃ V ≤ U, AvoidsThrough B V n := by
  let J := Σ k : Fin (n+1), Fin (n+1) × (Fin k.val ↪ I)
  let Q (j : J) (V : I → Cell μ A) := Avoids B V j.1.val j.2.1.val j.2.2
  obtain ⟨V,hV,m⟩ := finite_refine Q (fun _ _ _ h le => h.shrink le)
    (fun j V => refine_one avoid V _ _ j.2.2) U
  refine ⟨V,hV,?_⟩
  intro k hk d hd e
  exact m ⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨d,Nat.lt_succ_of_le hd⟩,e⟩

end Crossings.Geometry
