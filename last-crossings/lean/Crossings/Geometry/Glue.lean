module
public import Crossings.Geometry.Cut
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The open set of discarded levels, its component witnesses, and Borel images. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


namespace Window
variable (W : Window U H J x)
include W
variable {S : ℝ → ℝ → Prop} {A : Set ℝ}

theorem band_open : IsOpen W.band := isOpen_Ioo

theorem band_finite : volume W.band ≠ ⊤ := by simp [band,Real.volume_Ioo]

theorem interval_band {a b : ℝ} (ha : W.h₀ ≤ a) (hb : b ≤ W.θ) : Ioo a b ⊆ W.band :=
  Ioo_subset_Ioo ha hb

theorem closed_band {a b : ℝ} (ha : a ∈ W.band) (hb : b ∈ W.band) :
    Icc a b ⊆ W.band := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩

theorem q_measurable : Measurable W.q := W.q_mono.measurable

theorem q_image_measurable (sub : A ⊆ W.band) (meas : MeasurableSet A) :
    MeasurableSet (W.q '' A) := by
  have he : W.q '' A = W.p ⁻¹' A ∩ {t : ℝ | W.q (W.p t) = t} := by
    ext t
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact ⟨show W.p (W.q h) ∈ A by rwa [W.p_q (sub hh)],congrArg W.q (W.p_q (sub hh))⟩
    · rintro ⟨hp,he⟩
      exact ⟨W.p t,hp,he⟩
  rw [he]
  exact (W.p_cont.measurable meas).inter
    (measurableSet_eq_fun (W.q_measurable.comp W.p_cont.measurable) measurable_id)

theorem q_image_subset (A : Set ℝ) : W.q '' A ⊆ Icc 0 W.T :=
  image_subset_iff.mpr (fun h _ => W.q_mem h)

theorem q_image_finite (A : Set ℝ) : volume (W.q '' A) ≠ ⊤ :=
  measure_ne_top_of_subset (W.q_image_subset A) isCompact_Icc.measure_lt_top.ne

theorem jump_countable : {h | ¬ ContinuousAt W.q h}.Countable :=
  W.q_mono.countable_not_continuousAt

theorem removed_open (S : ℝ → ℝ → Prop) : IsOpen (W.removed S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨c,d,hc,hd,h,hs⟩
  exact ⟨Ioo c d,fun _ ht => ⟨c,d,hc,hd,ht,hs⟩,isOpen_Ioo,h⟩

theorem removed_subset (S : ℝ → ℝ → Prop) : W.removed S ⊆ W.band := by
  rintro _ ⟨c,d,hc,hd,h,_⟩
  exact W.interval_band hc.1.le hd.2.le h

theorem G_subset (S : ℝ → ℝ → Prop) : W.G S ⊆ W.band := fun _ h => h.1

theorem G_disjoint (S : ℝ → ℝ → Prop) : Disjoint (W.G S) (W.removed S) :=
  disjoint_left.mpr (fun _ h => h.2.1)

theorem G_measurable (S : ℝ → ℝ → Prop) : MeasurableSet (W.G S) := by
  have hm : MeasurableSet {x | ContinuousAt W.q x} := by
    simpa only [compl_ofPred,not_not] using W.jump_countable.measurableSet.compl
  exact W.band_open.measurableSet.inter ((W.removed_open S).measurableSet.compl.inter hm)

theorem q_continuousOn (S : ℝ → ℝ → Prop) : ContinuousOn W.q (W.G S) :=
  fun _ h => h.2.2.continuousWithinAt

theorem G_countable_loss (S : ℝ → ℝ → Prop) :
    (W.band \ (W.G S ∪ W.removed S)).Countable := by
  apply W.jump_countable.mono
  rintro x ⟨hx,hn⟩ hc
  exact hn (Or.inl ⟨hx,fun h => hn (Or.inr h),hc⟩)

variable {F : Type*} {R : ℝ → F → Prop}

/-- A common affine constant on each shadow interval supplies the
same constant on a neighbourhood of every discarded level. -/
theorem local_witness
    (loc : ∀ c d, c ∈ W.band → d ∈ W.band → c < d → S c d →
      ∃ z, ∀ t ∈ Icc c d, R t z)
    {h : ℝ} (hh : h ∈ W.removed S) :
    ∃ z, ∀ᶠ t in 𝓝 h, R t z := by
  obtain ⟨c,d,hc,hd,ht,hs⟩ := hh
  obtain ⟨z,hz⟩ := loc c d hc hd (ht.1.trans ht.2) hs
  have e : ∀ᶠ t in 𝓝 h, t ∈ Ioo c d := isOpen_Ioo.mem_nhds ht
  exact ⟨z,e.mono (fun _ hu => hz _ (Ioo_subset_Icc_self hu))⟩

/-- Constants are unique on any pair of distinct levels. Gluing is
on a connected set of actual levels, even when q has jumps there. -/
theorem glue
    (loc : ∀ c d, c ∈ W.band → d ∈ W.band → c < d → S c d →
      ∃ z, ∀ t ∈ Icc c d, R t z)
    (unique : ∀ c d, c ∈ W.band → d ∈ W.band → c < d →
      ∀ z z', R c z → R d z → R c z' → R d z' → z = z')
    (conn : IsConnected A) (sub : A ⊆ W.removed S) :
    ∃ z, ∀ h ∈ A, ∀ᶠ t in 𝓝 h, R t z := by
  let B (z : F) := interior {t : ℝ | R t z}
  obtain ⟨x,hx⟩ := conn.1
  obtain ⟨z,hz⟩ := W.local_witness loc (sub hx)
  let V := ⋃ y ≠ z, B y
  have op : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_interior))
  have cov : A ⊆ B z ∪ V := by
    intro t ht
    obtain ⟨y,hy⟩ := W.local_witness loc (sub ht)
    by_cases e : y = z
    · subst y
      exact Or.inl (mem_interior_iff_mem_nhds.mpr hy)
    exact Or.inr (mem_iUnion₂.mpr ⟨y,e,mem_interior_iff_mem_nhds.mpr hy⟩)
  refine ⟨z,?_⟩
  intro t ht
  rcases cov ht with h|h
  · exact mem_interior_iff_mem_nhds.mp h
  obtain ⟨c,hc,cz,cv⟩ := conn.2 (B z) V isOpen_interior op cov
    ⟨x,hx,mem_interior_iff_mem_nhds.mpr hz⟩ ⟨t,ht,h⟩
  obtain ⟨y,ne,cy⟩ := mem_iUnion₂.mp cv
  have hcb := W.removed_subset S (sub hc)
  have e : ∀ᶠ d in 𝓝[>] c, d ∈ W.band ∧ d ∈ B z ∧ d ∈ B y :=
    nhdsWithin_le_nhds ((W.band_open.inter (isOpen_interior.inter isOpen_interior)).mem_nhds
      ⟨hcb,cz,cy⟩)
  obtain ⟨d,⟨db,dz,dy⟩,cd⟩ := (e.and (self_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] c, d ∈ Ioi c)).exists
  exact False.elim (ne (unique c d hcb db cd y z (interior_subset cy) (interior_subset dy)
    (interior_subset cz) (interior_subset dz)))

theorem glue_segment
    (loc : ∀ c d, c ∈ W.band → d ∈ W.band → c < d → S c d →
      ∃ z, ∀ t ∈ Icc c d, R t z)
    (unique : ∀ c d, c ∈ W.band → d ∈ W.band → c < d →
      ∀ z z', R c z → R d z → R c z' → R d z' → z = z')
    {u v : ℝ} (h : u ≤ v) (sub : Icc u v ⊆ W.removed S) :
    ∃ z, ∀ t ∈ Icc u v, R t z := by
  obtain ⟨z,hz⟩ := W.glue loc unique ⟨nonempty_Icc.mpr h,isPreconnected_Icc⟩ sub
  exact ⟨z,fun t ht => (hz t ht).self_of_nhds⟩

end Window
end Crossings.Geometry
