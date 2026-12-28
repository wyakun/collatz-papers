module
public import Crossings.Geometry.Refine
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Data.Vector.Basic

/-! A binary tree simultaneously avoiding all closed exceptional sets in each arity. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology


open PiNat

abbrev Node (n : ℕ) := List.Vector Bool n

def initialNode (x : ℕ → Bool) (n : ℕ) : Node n := ⟨res x n,res_length x n⟩

theorem eventually_separate {k : ℕ} {v : Fin k → (ℕ → Bool)} (h : Injective v) :
    ∀ᶠ n in atTop, Injective (fun i => initialNode (v i) (n+1)) := by
  change ∀ᶠ n in atTop, ∀ i j, initialNode (v i) (n+1) = initialNode (v j) (n+1) → i = j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases eq : i = j
  · exact Eventually.of_forall (fun _ _ => eq)
  have ne : ¬∀ m, v i m = v j m := fun r => eq (h (funext r))
  obtain ⟨m,hm⟩ := not_forall.mp ne
  filter_upwards [eventually_ge_atTop m] with n hn e
  exact False.elim (hm (res_eq_res.mp (congrArg Subtype.val e) (Nat.lt_succ_of_le hn)))

variable {μ : Measure ℝ} {A : Set ℝ} {B : Tests}

structure Next (B : Tests) (n : ℕ) (U : Node n → Cell μ A)
    (V : Node (n+1) → Cell μ A) (r : ℝ) : Prop where
  inside : ∀ (w : Node n) b, V (w.cons b) ≤ U w
  disj : ∀ w : Node n, Disjoint (V (w.cons false)).carrier (V (w.cons true)).carrier
  small : ∀ w, Metric.ediam (V w).carrier ≤ ENNReal.ofReal r
  avoids : AvoidsThrough B V n

theorem next_exists [NullSingletonClass μ] (avoid : Avoidable μ A B) (n : ℕ)
    (U : Node n → Cell μ A) {r : ℝ} (hr : 0 < r) :
    ∃ V, Next B n U V r := by
  choose F le diam dis using fun w => (U w).split hr
  let L (w : Node (n+1)) := F w.tail w.head
  obtain ⟨V,hV,test⟩ := refine_all avoid n L
  have p (w : Node n) (b : Bool) : V (w.cons b) ≤ F w b := by
    simpa only [L,List.Vector.head_cons,List.Vector.tail_cons] using hV (w.cons b)
  refine ⟨V,fun w b => (p w b).trans (le w b),?_,?_,test⟩
  · exact fun w => (dis w).mono (p w false) (p w true)
  · intro w
    exact (Metric.ediam_mono (hV w)).trans (diam _ _)

abbrev Tree (μ : Measure ℝ) (A : Set ℝ) := ∀ n : ℕ, Node n → Cell μ A

theorem tree_exists [NullSingletonClass μ] (avoid : Avoidable μ A B) (K : Cell μ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ D : Tree μ A, ∀ n, Next B n (D n) (D (n+1)) (r n) := by
  choose F hF using fun n U => next_exists avoid n U (hr n)
  let D : Tree μ A := Nat.rec (motive := fun n => Node n → Cell μ A) (fun _ => K) F
  exact ⟨D,fun n => hF n (D n)⟩

def Tree.scheme (D : Tree μ A) (l : List Bool) : Set ℝ :=
  (D l.length ⟨l,rfl⟩).carrier

theorem Tree.at_node (D : Tree μ A) {l : List Bool} {n : ℕ} (h : l.length = n) :
    D.scheme l = (D n ⟨l,h⟩).carrier := by
  subst n
  rfl

namespace Tree
variable {D : Tree μ A} {r : ℕ → ℝ}
  (next : ∀ n, Next B n (D n) (D (n+1)) (r n))
include next

theorem antitone : CantorScheme.ClosureAntitone D.scheme := by
  intro l b
  rw [(show IsClosed (D.scheme (b::l)) from (D _ _).compact.isClosed).closure_eq]
  exact (next l.length).inside ⟨l,rfl⟩ b

theorem disjoint : CantorScheme.Disjoint D.scheme := by
  intro l a b h
  have d := (next l.length).disj ⟨l,rfl⟩
  cases a <;> cases b
  · contradiction
  · exact d
  · exact d.symm
  · contradiction

theorem vanishing (hr : Tendsto r atTop (𝓝 0)) : CantorScheme.VanishingDiam D.scheme := by
  intro x
  have lim := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at lim
  rw [← tendsto_add_atTop_iff_nat 1]
  apply Tendsto.squeeze tendsto_const_nhds lim (fun _ => zero_le)
  intro n
  dsimp only
  rw [D.at_node (res_length x (n+1))]
  exact (next n).small _

/-- The tree induces a continuous injection on the entire binary
sequence space. Each tuple of distinct branches eventually has
pairwise distinct nodes at every subsequent stage. -/
theorem injective_map (hr : Tendsto r atTop (𝓝 0)) :
    ∃ g : (ℕ → Bool) → ℝ, Continuous g ∧ Injective g ∧ range g ⊆ A ∧
      ∀ k (v : Fin k → ℕ → Bool), Injective v → ∀ m, B k m (g ∘ v) := by
  have d := vanishing next hr
  have a := antitone next
  have h := disjoint next
  have total : (CantorScheme.inducedMap D.scheme).1 = univ :=
    a.map_of_vanishingDiam d (fun l => (D l.length ⟨l,rfl⟩).nonempty)
  let g (x : ℕ → Bool) := (CantorScheme.inducedMap D.scheme).2 ⟨x,by rw [total]; trivial⟩
  have mem (x : ℕ → Bool) (n : ℕ) : g x ∈ (D n (initialNode x n)).carrier := by
    rw [show (D n (initialNode x n)).carrier = _ from (D.at_node (res_length x n)).symm]
    exact CantorScheme.map_mem ⟨x,by rw [total]; trivial⟩ n
  refine ⟨g,?_,?_,?_,?_⟩
  · apply d.map_continuous.comp
    fun_prop
  · intro x y hxy
    exact congrArg Subtype.val (h.map_injective hxy)
  · rintro _ ⟨x,rfl⟩
    exact (D _ _).inside (mem x 0)
  · intro k v hv m
    obtain ⟨n,inj,kn,mn⟩ := ((eventually_separate hv).and
      ((eventually_ge_atTop k).and (eventually_ge_atTop m))).exists
    let e : Fin k ↪ Node (n+1) := ⟨fun i => initialNode (v i) (n+1),inj⟩
    exact (next n).avoids k kn m mn e (g ∘ v) (fun i => mem _ _)

end Tree

end Crossings.Geometry
