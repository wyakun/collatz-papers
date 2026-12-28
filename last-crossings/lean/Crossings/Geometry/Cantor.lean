module
public import Crossings.Geometry.Tree
public import Mathlib.Topology.Homeomorph.Lemmas

/-! A single Cantor subset for every arity and every ordered tuple of distinct points. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {μ : Measure ℝ} {A : Set ℝ} {T : ℝ} {C S : ℝ → ℝ → Prop}
  {P : Event} {f : ℝ → ℝ}

/-- A Cantor set with its subspace topology. -/
def IsCantor (K : Set ℝ) : Prop := Nonempty ((ℕ → Bool) ≃ₜ K)

theorem cantor_range {g : (ℕ → Bool) → ℝ} (c : Continuous g) (i : Injective g) :
    IsCantor (range g) :=
  ⟨(c.isClosedEmbedding i).isEmbedding.toHomeomorph⟩

def AllDistinct (K : Set ℝ) (f : ℝ → ℝ) (P : Event) : Prop :=
  ∀ k (v : Fin k → ℝ), (∀ i, v i ∈ K) → Injective v → P k (f ∘ v)

theorem cantor_event [NullSingletonClass μ] [μ.InnerRegularCompactLTTop]
    (event : EventData T C P) (map : MapsTo f A (Icc 0 T))
    (cont : ∀ x ∈ A, ContinuousAt f x) (inj : InjOn f A) (null : ClassesNull A f C μ)
    (hm : MeasurableSet A) (fin : μ A ≠ ⊤) (pos : 0 < μ A) :
    ∃ K ⊆ A, IsCantor K ∧ IsCantor (f '' K) ∧ AllDistinct K f P := by
  obtain ⟨U⟩ := Cell.exists_of_positive hm fin pos
  obtain ⟨B,avoid,good⟩ := avoidable_tests event map cont null
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨D,next⟩ := tree_exists avoid U r hr
  obtain ⟨g,cg,ig,sub,hg⟩ := Tree.injective_map next lim
  refine ⟨range g,sub,cantor_range cg ig,?_,?_⟩
  · rw [← range_comp]
    apply cantor_range
    · rw [continuous_iff_continuousAt]
      intro x
      exact (cont _ (sub (mem_range_self x))).comp cg.continuousAt
    · exact fun _ _ h => ig (inj (sub (mem_range_self _)) (sub (mem_range_self _)) h)
  · intro k v hv i
    choose w hw using hv
    have e : g ∘ w = v := funext hw
    have iw : Injective w := by
      intro j l h
      apply i
      rw [← hw j,← hw l,h]
    apply good k v (fun j => sub ⟨w j,hw j⟩)
    rw [← e]
    exact hg k w iw

theorem time_cantor (event : EventData T C P) (classes : TimeClasses T C)
    (pos : 0 < volume.real (times T C)) :
    ∃ K ⊆ times T C, IsCantor K ∧ AllDistinct K id P := by
  have fin := measure_ne_top_of_subset (times_subset T C) (by simp [Real.volume_Ioo] :
    volume (Ioo 0 T) ≠ ⊤)
  have p : 0 < volume (times T C) := pos_of_ne_zero (by
    intro h
    simp [Measure.real,h] at pos)
  obtain ⟨K,hK,hc,_,good⟩ := cantor_event event
    (show MapsTo id (times T C) (Icc 0 T) from fun _ h => Ioo_subset_Icc_self h.1)
    (fun _ _ => continuousAt_id) (injOn_id _) (fun _ h => time_cover_null h)
    classes.times_measurable fin p
  exact ⟨K,hK,hc,good⟩

namespace Window
variable (W : Window U H J x)
include W

theorem atomless_sample (event : EventData W.T C P) (light : W.Light S C)
    (k : ℕ) (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, (∀ i, v i ∈ W.G S) → P k (W.q ∘ v) := by
  let _ : ∀ i, NullSingletonClass (μ i) := fun i => singleton_null_of_atomless (μ i)
  exact W.diffuse_sample event light k μ

theorem level_cantor (event : EventData W.T C P) (light : W.Light S C)
    {V : Set ℝ} (meas : MeasurableSet V) (large : ¬ (W.G S ∩ V).Countable) :
    ∃ K ⊆ W.G S ∩ V, IsCantor K ∧ IsCantor (W.q '' K) ∧ AllDistinct K W.q P := by
  have hm := (W.G_measurable S).inter meas
  obtain ⟨ν,prob,atom,_,p⟩ := supported_probability hm large
  have null : ClassesNull (W.G S ∩ V) W.q C ν := by
    intro E h
    apply measure_mono_null _ (W.classes_null light ν E h)
    exact fun _ x => ⟨x.1,x.2.1⟩
  have sub : W.G S ∩ V ⊆ W.band := inter_subset_left.trans (W.G_subset S)
  exact cantor_event event (fun _ _ => W.q_mem _) (fun _ h => h.1.2.2)
    (W.q_strict.injOn.mono sub) null hm (measure_ne_top _ _) (by rw [p]; exact one_pos)

end Window
end Crossings.Geometry
