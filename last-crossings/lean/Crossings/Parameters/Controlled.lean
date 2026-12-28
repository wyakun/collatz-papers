module
public import Crossings.Parameters.Complex
public import Crossings.Observations
public import Crossings.Geometry.Basic
public import Mathlib.Topology.Sequences

/-! Closed exceptional sets for affine changes over diagonal coefficient fields. -/
@[expose] public section
noncomputable section
namespace Crossings.Parameters
open Filter Set Arithmetic Geometry

open scoped Topology
variable {U : Ultrafilter ℕ}


/-- The canonical representatives at nearby dates differ in the double
ultrapower by an invertible affine map over the diagonal field. -/
def Controlled (F : Subfield (A U)) (T : ℝ) (f : ℝ → A U) : Prop :=
  ∀ (t : ℝ), t ∈ Icc 0 T → ∀ u : ℕ → ℝ, (∀ n, u n ∈ Icc 0 T) →
    Tendsto u atTop (𝓝 t) →
    ∃ a b : LF F, a ≠ 0 ∧ seq U (f ∘ u) = const U _ (f t) * a.val + b.val

variable {F : Subfield (A U)} {T : ℝ} {f : ℝ → A U}

theorem Controlled.mono {G : Subfield (A U)} (h : Controlled F T f) (le : F ≤ G) :
    Controlled G T f := by
  intro t ht u hu l
  obtain ⟨a,b,e,g⟩ := h t ht u hu l
  exact ⟨⟨a,LF_mono le a.property⟩,⟨b,LF_mono le b.property⟩,
    fun j => e (Subtype.ext (congrArg (fun z : LF G => z.val) j)),g⟩

theorem Controlled.preserve (h : Controlled F T f) (cof : (U : Filter ℕ) ≤ atTop)
    {I : Type*} {v : I → ℝ} (hv : ∀ i, v i ∈ Icc 0 T)
    {u : ℕ → I → ℝ} (hu : ∀ n i, u n i ∈ Icc 0 T) (l : Tendsto u atTop (𝓝 v))
    (g : AlgebraicIndependent F (f ∘ v)) :
    AlgebraicIndependent (LF F) (fun i => seq U fun n => f (u n i)) := by
  choose a b ha he using fun i => h (v i) (hv i) (fun n => u n i)
    (fun n => hu n i) (tendsto_pi_nhds.mp l i)
  have eq : (fun i => seq U fun n => f (u n i)) =
      (fun i => const U _ (f (v i)) * (a i).val + (b i).val) := funext he
  rw [eq]
  exact affine_independent (diag_ai cof g) a b ha

theorem fsigma_cover {X ι : Type*} [TopologicalSpace X] [Countable ι] [Nonempty ι]
    {B : Set X} (C : ι → Set X) (sub : B ⊆ ⋃ i, C i) (cl : ∀ i, closure (C i) ⊆ B) :
    Geometry.IsFσ B := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  refine ⟨fun n => closure (C (e n)),fun _ => isClosed_closure,Subset.antisymm ?_
    (iUnion_subset fun _ => cl _)⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
  obtain ⟨n,rfl⟩ := he i
  exact mem_iUnion.mpr ⟨n,subset_closure hi⟩

local instance (k : ℕ) : Countable (Fin k →₀ ℕ) :=
  Function.Injective.countable (f := fun x : Fin k →₀ ℕ => (x : Fin k → ℕ))
    DFunLike.coe_injective

theorem Controlled.fsigma (h : Controlled F T f) (cof : (U : Filter ℕ) ≤ atTop)
    (hf : Tame F) {b : Set (A U)} (hb : b.Countable) (k : ℕ) :
    Geometry.IsFσ {v : Fin k → ℝ | (∀ i, v i ∈ Icc 0 T) ∧
      ¬ AlgebraicIndependent (enlarge F b) (f ∘ v)} := by
  classical
  obtain ⟨C⟩ := hf b hb
  let D := fun p : Finset (Fin k →₀ ℕ) × ℕ => {v : Fin k → ℝ |
    (∀ i, v i ∈ Icc 0 T) ∧ C.Fails p.1 p.2 (f ∘ v)}
  apply fsigma_cover D
  · rintro v ⟨hv,fail⟩
    obtain ⟨t,n,h₁⟩ := C.failures fail
    exact mem_iUnion.mpr ⟨(t,n),hv,h₁⟩
  · intro p v hv
    obtain ⟨u,hu,l⟩ := mem_closure_iff_seq_limit.mp hv
    have a : ∀ i, v i ∈ Icc 0 T := fun i => isClosed_Icc.mem_of_tendsto
      (tendsto_pi_nhds.mp l i) (Eventually.of_forall fun n => (hu n).1 i)
    refine ⟨a,fun free => ?_⟩
    have bad := C.persists (x := fun n => f ∘ u n) (t := p.1) (k := p.2) (fun n => (hu n).2)
    exact bad (ai_mono inf_le_left ((h.mono (base F b)).preserve cof a
      (fun n => (hu n).1) l free))

/-- A bounded format on a compact interval gives finitely many classes
as soon as any converging sequence in it coalesces along U. -/
theorem finite_fibers (U : Ultrafilter ℕ) {C : ℝ → ℝ → Prop} {S : Set ℝ}
    (sub : S ⊆ Icc 0 T) (rule : ∀ t ∈ Icc 0 T, ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) →
      Tendsto u atTop (𝓝 t) → ∀ᶠ n in (U : Filter ℕ), C t (u n)) :
    ∃ a : Finset ℝ, (∀ i ∈ a, i ∈ Icc 0 T) ∧ ∀ t ∈ S, ∃ i ∈ a, C i t := by
  classical
  let B := fun t => {u ∈ S | ¬ C t u}
  have key (t : ℝ) (ht : t ∈ Icc 0 T) : t ∉ closure (B t) := by
    intro e
    obtain ⟨u,hu,l⟩ := mem_closure_iff_seq_limit.mp e
    obtain ⟨n,hn⟩ := (rule t ht u (fun n => (hu n).1) l).exists
    exact (hu n).2 hn
  obtain ⟨a,ha,sa⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc 0 T)
    (fun t => (closure (B t))ᶜ)
    (fun t ht => isClosed_closure.isOpen_compl.mem_nhds (key t ht))
  refine ⟨a,fun i hi => ha i hi,fun t ht => ?_⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (sa (sub ht))
  exact ⟨i,hi,Classical.byContradiction fun n => h (subset_closure ⟨ht,n⟩)⟩

def Tight (F : Subfield (A U)) (T : ℝ) (f : ℝ → A U) (C : ℝ → ℝ → Prop) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ u : ℕ → ℝ, (∀ n, u n ∈ Icc 0 T) → Tendsto u atTop (𝓝 t) →
    IsAlgebraic (extended F) (seq U (f ∘ u)) → ∀ᶠ n in (U : Filter ℕ), C t (u n)


theorem Tight.exceptional {C : ℝ → ℝ → Prop}
    (h : Tight F T f C) (hf : Tame F) {b : Set (A U)} (hb : b.Countable) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc 0 T ∧
      ∀ t ∈ Icc 0 T, IsAlgebraic (enlarge F b) (f t) → ∃ u ∈ D, C u t := by
  classical
  obtain ⟨L⟩ := hf b hb
  let D := fun p : Finset (Fin 1 →₀ ℕ) × ℕ =>
    {t ∈ Icc 0 T | L.Fails p.1 p.2 ![f t]}
  have g (p : Finset (Fin 1 →₀ ℕ) × ℕ) :
      ∃ a : Finset ℝ, (∀ i ∈ a, i ∈ Icc 0 T) ∧ ∀ t ∈ D p, ∃ i ∈ a, C i t := by
    apply finite_fibers U (S := D p) (fun _ h => h.1)
    intro t ht u hu l
    apply h t ht u (fun n => (hu n).1) l
    by_contra e
    have a : AlgebraicIndependent (extended F) ![seq U (f ∘ u)] :=
      algebraicIndependent_iff_transcendental.mpr e
    have bad := L.persists (x := fun n => ![f (u n)]) (t := p.1) (k := p.2)
      (fun n => (hu n).2)
    have eq : (fun i : Fin 1 => seq U (fun n => ![f (u n)] i)) = ![seq U (f ∘ u)] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [eq] at bad
    exact bad (ai_mono inf_le_right a)
  choose a ha ga using g
  refine ⟨⋃ p, (a p : Set ℝ),countable_iUnion (fun p => (a p).countable_toSet),
    iUnion_subset (fun p i hi => ha p i hi),?_⟩
  intro t ht alg
  obtain ⟨w,n,r⟩ := L.failures (x := ![f t]) fun ai =>
    algebraicIndependent_iff_transcendental.mp ai alg
  obtain ⟨i,hi,e⟩ := ga (w,n) t ⟨ht,r⟩
  exact ⟨i,mem_iUnion.mpr ⟨_,hi⟩,e⟩

end Crossings.Parameters
