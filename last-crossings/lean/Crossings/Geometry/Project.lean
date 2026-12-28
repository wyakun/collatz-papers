module
public import Crossings.Geometry.Crossing

/-! Passing from an auxiliary event to the asserted independence properties, including maximality. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {P Q : Event} {T : ℝ} {A : Set ℝ} {f : ℝ → ℝ}
variable {S C : ℝ → ℝ → Prop} {ε : ℝ}

theorem AtomlessOn.project (E : AtomlessOn A f P)
    (map : MapsTo f A (Icc 0 T)) (imp : ∀ k v, (∀ i, v i ∈ Icc 0 T) → P k v → Q k v) :
    AtomlessOn A f Q := by
  intro k μ _ _
  exact (E k μ).mono fun v h hv => imp k _ (fun i => map (hv i)) (h hv)

theorem LebesgueOn.project (E : LebesgueOn A f P)
    (meas : MeasurableSet A) (map : MapsTo f A (Icc 0 T))
    (imp : ∀ k v, (∀ i, v i ∈ Icc 0 T) → P k v → Q k v) : LebesgueOn A f Q := by
  intro k
  rw [ae_restrict_iff' (measurable_tuples meas k)]
  exact ((ae_restrict_iff' (measurable_tuples meas k)).mp (E k)).mono
    fun v h hv => imp k _ (fun i => map (hv i)) (h hv)

theorem AllDistinct.project (E : AllDistinct A f P)
    (map : MapsTo f A (Icc 0 T)) (imp : ∀ k v, (∀ i, v i ∈ Icc 0 T) → P k v → Q k v) :
    AllDistinct A f Q := fun k v hv inj =>
  imp k _ (fun i => map (hv i)) (E k v hv inj)

namespace Window
variable {W : Window U H J x}

/-- For necessity in the atomless maximality statement, only the
obstruction on pairs inside one component is used. -/
theorem countable_extra (dep : W.Dependent S Q) (sub : A ⊆ W.band) (meas : MeasurableSet A)
    (good : AtomlessOn A W.q Q) : (A \ W.G S).Countable := by
  have each : ∀ p : W.Boxes S, (W.boxDomain A p).Countable := by
    intro p
    by_contra large
    have hm : MeasurableSet (W.boxDomain A p) := meas.inter measurableSet_Ioo
    obtain ⟨ν,prob,diff,atom,m⟩ := supported_probability hm large
    exact W.pair_fails dep p.property inter_subset_right inter_subset_left hm
      (μ := ν) (zero_lt_one.trans_eq m.symm) (good 2 (fun _ => ν))
  exact (W.jump_countable.union (countable_iUnion each)).mono (W.box_cover sub)

/-- Likewise the pair obstruction alone excludes a positive measure
of extra levels. -/
theorem null_extra (dep : W.Dependent S Q) (sub : A ⊆ W.band) (meas : MeasurableSet A)
    (good : LebesgueOn A W.q Q) : volume (A \ W.G S) = 0 := by
  have each : ∀ p : W.Boxes S, volume (W.boxDomain A p) = 0 := by
    intro p
    by_contra large
    have hm : MeasurableSet (W.boxDomain A p) := meas.inter measurableSet_Ioo
    have ok := good 2
    rw [ae_restrict_iff' (measurable_tuples meas _)] at ok
    exact W.pair_fails dep p.property inter_subset_right inter_subset_left hm
      (pos_of_ne_zero large) ok
  exact measure_mono_null (W.box_cover sub)
    (measure_union_null (W.jump_countable.measure_zero _) (measure_iUnion_null each))

/-- No Fσ representation is required for the target event itself.
Its pair obstruction is required separately for maximality. -/
theorem LastCrossings.project (L : W.LastCrossings S P)
    (imp : ∀ k v, (∀ i, v i ∈ Icc 0 W.T) → P k v → Q k v)
    (dep : W.Dependent S Q) : W.LastCrossings S Q where
  measurable := L.measurable
  cutoff := L.cutoff
  ordered := L.ordered
  gain := L.gain
  strict := L.strict
  equality := L.equality
  range_gain := L.range_gain
  leb := L.leb.project L.measurable (fun _ _ => W.q_mem _) imp
  diffuse := L.diffuse.project (fun _ _ => W.q_mem _) imp
  cantor V mv large := by
    obtain ⟨K,s,c,d,g⟩ := L.cantor V mv large
    exact ⟨K,s,c,d,g.project (fun _ _ => W.q_mem _) imp⟩
  stable := L.stable
  simultaneous := fun _ _ h g _ a _ l => W.event_for_dates h g a l
  dependent := dep
  maximal A sub meas := by
    obtain ⟨p,q⟩ := L.maximal A sub meas
    exact ⟨⟨countable_extra dep sub meas,
      fun h => (p.mpr h).project (fun _ _ => W.q_mem _) imp⟩,
      ⟨null_extra dep sub meas,
      fun h => (q.mpr h).project meas (fun _ _ => W.q_mem _) imp⟩⟩

theorem TimeCrossings.project (L : W.TimeCrossings C P ε)
    (imp : ∀ k v, (∀ i, v i ∈ Icc 0 W.T) → P k v → Q k v) :
    W.TimeCrossings C Q ε where
  inside := L.inside
  measurable := L.measurable
  size := L.size
  leb := L.leb.project L.measurable (fun _ h => Ioo_subset_Icc_self h.1) imp
  cantor := by
    obtain ⟨K,s,c,g⟩ := L.cantor
    exact ⟨K,s,c,g.project (fun _ h => Ioo_subset_Icc_self (s h).1) imp⟩


end Window
end Crossings.Geometry
