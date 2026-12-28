module
public import Crossings.Geometry.Glue
public import Crossings.Geometry.TimeClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Fubini induction for arbitrary finite lists of observations on the level or time axis. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {T : ℝ} {C S : ℝ → ℝ → Prop} {P : Event} {A : Set ℝ} {f : ℝ → ℝ}

theorem IsFσ.measurable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {E : Set Y} (h : IsFσ E) : MeasurableSet E := by
  obtain ⟨D,cD,rfl⟩ := h
  exact MeasurableSet.iUnion (fun n => (cD n).measurableSet)

theorem measurable_tuples (h : MeasurableSet A) (k : ℕ) :
    MeasurableSet {v : Fin k → ℝ | ∀ i, v i ∈ A} := by
  rw [show {v : Fin k → ℝ | ∀ i, v i ∈ A} =
    ⋂ i, (fun v : Fin k → ℝ => v i) ⁻¹' A by ext; simp]
  exact MeasurableSet.iInter (fun i => measurable_pi_apply i h)

theorem cons_comp {X Y : Type*} {k : ℕ} (f : X → Y) (v : Fin k → X) (t : X) :
    f ∘ (Fin.cons t v : Fin (k+1) → X) = Fin.cons (f t) (f ∘ v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

def Pullback (A : Set ℝ) (f : ℝ → ℝ) (P : Event) : Event :=
  fun k v => (∀ i, v i ∈ A) → P k (f ∘ v)

theorem pullback_measurable (bad : BadFsigma P T)
    (meas : MeasurableSet A) (mf : Measurable f) (map : MapsTo f A (Icc 0 T)) (k : ℕ) :
    MeasurableSet {v | Pullback A f P k v} := by
  let B := {v : Fin k → ℝ | (∀ i, v i ∈ Icc 0 T) ∧ ¬ P k v}
  have mb : MeasurableSet B := (bad k).measurable
  have mc : Measurable (fun v : Fin k → ℝ => f ∘ v) :=
    Measurable.of_eval (fun i => mf.comp (measurable_pi_apply i))
  have eq : {v | Pullback A f P k v} = ({v : Fin k → ℝ | ∀ i, v i ∈ A} ∩
      (fun v => f ∘ v) ⁻¹' B)ᶜ := by
    ext v
    constructor
    · rintro h ⟨hv,_,ne⟩
      exact ne (h hv)
    · intro h hv
      by_contra ne
      exact h ⟨hv,fun i => map (hv i),ne⟩
  rw [eq]
  exact ((measurable_tuples meas k).inter (mc mb)).compl

def ClassesNull (A : Set ℝ) (f : ℝ → ℝ) (C : ℝ → ℝ → Prop) (μ : Measure ℝ) : Prop :=
  ∀ E, ClassCover C E → μ (f ⁻¹' E ∩ A) = 0

theorem ae_cons (event : EventData T C P) (map : MapsTo f A (Icc 0 T))
    {μ : Measure ℝ} (null : ClassesNull A f C μ)
    {k : ℕ} {v : Fin k → ℝ} (hv : Pullback A f P k v) :
    ∀ᵐ t ∂μ, Pullback A f P (k+1) (Fin.cons t v) := by
  by_cases h : ∀ i, v i ∈ A
  · rw [ae_iff]
    apply measure_mono_null _ (null _ (event.exc _ _ (fun i => map (h i)) (hv h)))
    intro t ht
    constructor
    · refine ⟨map ?_,?_⟩
      · by_contra ne
        exact ht (fun m => False.elim (ne (by simpa using m 0)))
      · intro p
        apply ht
        intro _
        rwa [cons_comp]
    · by_contra ne
      exact ht (fun m => False.elim (ne (by simpa using m 0)))
  · apply Eventually.of_forall
    intro t ht
    exact False.elim (h (fun i => by simpa using ht i.succ))

/-- Each coordinate may have its own marginal. It suffices that every
countable class cover be null for that marginal on the sampling set. -/
theorem ae_event (event : EventData T C P)
    (meas : MeasurableSet A) (mf : Measurable f) (map : MapsTo f A (Icc 0 T))
    (k : ℕ) (μ : Fin k → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (null : ∀ i, ClassesNull A f C (μ i)) :
    ∀ᵐ v ∂Measure.pi μ, Pullback A f P k v := by
  induction k with
  | zero => exact Eventually.of_forall (fun _ _ => event.empty _)
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    let ν : Fin k → Measure ℝ := fun i => μ ((0 : Fin (k+1)).succAbove i)
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) :=
      measurePreserving_piFinSuccAbove μ 0
    let Q := fun p : ℝ × (Fin k → ℝ) => Pullback A f P (k+1) (e.symm p)
    have hq : MeasurableSet {p | Q p} :=
      (pullback_measurable event.bad meas mf map _).preimage e.symm.measurable
    have hp : ∀ᵐ p ∂(μ 0).prod (Measure.pi ν), Q p := by
      rw [Measure.ae_prod_iff_ae_ae hq]
      apply (Measure.ae_ae_comm (p := fun t v => Q (t,v)) hq).mpr
      filter_upwards [ih ν (fun _ => null _)] with v hv
      exact (ae_cons event map (null 0) hv).mono (fun t ht => by
        change Pullback A f P _ (e.symm (t,v))
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero'] using ht)
    exact (he.quasiMeasurePreserving.tendsto_ae.eventually hp).mono (fun v h =>
      by simpa only [Q,e.symm_apply_apply] using h)

theorem volume_event (event : EventData T C P)
    (meas : MeasurableSet A) (mf : Measurable f) (map : MapsTo f A (Icc 0 T))
    (null : ClassesNull A f C volume) (k : ℕ) :
    ∀ᵐ v ∂volume.restrict {v : Fin k → ℝ | ∀ i, v i ∈ A}, P k (f ∘ v) := by
  rw [ae_restrict_iff' (measurable_tuples meas k)]
  exact ae_event event meas mf map k (fun _ => volume) (fun _ => null)

theorem time_sample (event : EventData T C P) (classes : TimeClasses T C) (k : ℕ) :
    ∀ᵐ v ∂volume.restrict {v : Fin k → ℝ | ∀ i, v i ∈ times T C}, P k v :=
  volume_event event classes.times_measurable measurable_id
    (fun _ h => Ioo_subset_Icc_self h.1) (fun _ h => time_cover_null h) k

namespace Window
variable (W : Window U H J x)
include W

/-- A single intercept class occurs at most countably often on G. -/
def Light (S C : ℝ → ℝ → Prop) : Prop :=
  ∀ D : Set ℝ, (∀ l ∈ D, ∀ r ∈ D, C l r) → (W.q ⁻¹' D ∩ W.G S).Countable

theorem light_of_classes
    (count : ∀ D : Set ℝ, D ⊆ Icc 0 W.T → (∀ l ∈ D, ∀ r ∈ D, C l r) →
      (W.q ⁻¹' D ∩ W.G S).Countable) : W.Light S C := by
  intro D h
  apply (count (D ∩ Icc 0 W.T) inter_subset_right (fun l hl r hr => h l hl.1 r hr.1)).mono
  exact fun x hx => ⟨⟨hx.1,W.q_mem _⟩,hx.2⟩

theorem light_cover (light : W.Light S C) {E : Set ℝ} (cover : ClassCover C E) :
    (W.q ⁻¹' E ∩ W.G S).Countable := by
  obtain ⟨D,sub,_,rel⟩ := cover
  apply (countable_iUnion (fun n => light (D n) (rel n))).mono
  intro h hh
  obtain ⟨n,m⟩ := mem_iUnion.mp (sub hh.1)
  exact mem_iUnion.mpr ⟨n,m,hh.2⟩

theorem classes_null (light : W.Light S C) (μ : Measure ℝ) [NullSingletonClass μ] :
    ClassesNull (W.G S) W.q C μ :=
  fun _ h => (W.light_cover light h).measure_zero μ

theorem diffuse_sample (event : EventData W.T C P) (light : W.Light S C)
    (k : ℕ) (μ : Fin k → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ v ∂Measure.pi μ, (∀ i, v i ∈ W.G S) → P k (W.q ∘ v) :=
  ae_event event (W.G_measurable S) W.q_measurable (fun _ _ => W.q_mem _) k μ
    (fun i => W.classes_null light (μ i))

theorem level_sample (event : EventData W.T C P) (light : W.Light S C) (k : ℕ) :
    ∀ᵐ v ∂volume.restrict {v : Fin k → ℝ | ∀ i, v i ∈ W.G S}, P k (W.q ∘ v) :=
  volume_event event (W.G_measurable S) W.q_measurable (fun _ _ => W.q_mem _)
    (W.classes_null light volume) k

end Window
end Crossings.Geometry
