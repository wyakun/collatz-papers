module
public import Crossings.Finite.Minimum
public import Crossings.Geometry.Volume

/-! §6.1. The upper bound uses one finite cover before the tolerance
is fixed. The lower bound uses one minimizing sequence in the same
ultrapower. Both arguments respect the order of the limits. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {k s : ℕ} {U : Ultrafilter ℕ} {C : Format}
    {N x : ℕ → ℕ} {a b : ℕ → ℝ} {A D : ℝ}
    {S : ℝ → ℝ → Prop}
section
variable {W : Window U (size N) N x}


theorem Common.local_value (cm : Common W S) {h : ℝ} (mem : h ∈ W.removed S) :
    ∃ z, h ∈ interior {y | ShadowValue W y z} := by
  obtain ⟨c,d,hc,hd,⟨ch,hD⟩,sh⟩ := mem
  obtain ⟨u,cu,uh⟩ := exists_between ch
  obtain ⟨v,hv,vd⟩ := exists_between hD
  obtain ⟨z,hz⟩ := cm u v (uh.trans hv) (fun y hy =>
    ⟨c,d,hc,hd,⟨cu.trans_le hy.1,hy.2.trans_lt vd⟩,sh⟩)
  exact ⟨z,mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    (Ioo_mem_nhds uh hv) (fun _ hy => hz _ (Set.Ioo_subset_Icc_self hy))⟩

theorem Common.finite_list (cm : Common W S) {K : Set ℝ} (sub : K ⊆ W.removed S)
    (c : IsCompact K) :
    ∃ (s : ℕ) (B : ℕ → Finset ℂ), (∀ n, (B n).card ≤ s) ∧
      ∀ h ∈ K, ∃ z : ℕ → ℚ, ShadowValue W h z ∧ ∀ n, (z n:ℂ) ∈ B n := by
  obtain ⟨T,ht⟩ := c.elim_finite_subcover (fun z => interior {y | ShadowValue W y z})
    (fun _ => isOpen_interior) (fun _ hy => Set.mem_iUnion.mpr (cm.local_value (sub hy)))
  refine ⟨T.card,fun n => T.image fun z => (z n:ℂ),fun _ => card_image_le,?_⟩
  intro h hh
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (ht hh)
  exact ⟨z,interior_subset hy,fun n => mem_image_of_mem (fun z : ℕ → ℚ => (z n:ℂ)) hz⟩

theorem levels_lim (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D) :
    Tendsto (fun n => ((levels (a n) (b n)).card : ℝ) / size N n) U
      (𝓝 ((D-A)/Real.log 2)) := by
  have t : Tendsto (fun n => (b n - a n)/size N n) U (𝓝 ((D-A)/Real.log 2)) := by
    simpa only [sub_div] using (ends_iff.mp hi).sub (ends_iff.mp lo)
  have l := t.sub W.grow.inv_tendsto_atTop
  have u := t.add W.grow.inv_tendsto_atTop
  rw [sub_zero] at l
  rw [add_zero] at u
  apply Tendsto.squeeze' l u
  · filter_upwards [band,W.grow_pos] with n h g
    simpa only [sub_div,one_div,Pi.inv_apply] using div_le_div_of_nonneg_right
      (levels_card h.left_nonneg h.2.1).1 g.le
  · filter_upwards [band,W.grow_pos] with n h g
    simpa only [add_div,one_div,Pi.inv_apply] using div_le_div_of_nonneg_right
      (levels_card h.left_nonneg h.2.1).2 g.le

theorem blocked_lower {B : ℕ → Finset ℂ} (lo : Ends U N a A) (hi : Ends U N b D)
    {K : Set ℝ} (c : IsCompact K) (sub : K ⊆ W.band ∩ Set.Ioo A D)
    (lists : ∀ h ∈ K, ∃ z : ℕ → ℚ, ShadowValue W h z ∧ ∀ n, (z n:ℂ) ∈ B n)
    {β r : ℝ} (pb : 0 < β) (lt : r < volume.real K) :
    ∀ᶠ n in (U : Filter ℕ), r / Real.log 2 <
      (blocked (x n) (N n) (a n) (b n) β (B n)).card / size N n := by
  let G := K \ {h | ¬ ContinuousAt W.q h}
  have ms : MeasurableSet G := c.measurableSet.diff W.jump_countable.measurableSet
  have fin : volume G ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset c.measure_lt_top.ne
  have p : ∀ h ∈ G, 0 ≤ h := fun _ m => (W.band_pos (sub m.1).1).le
  have e : volume.real G = volume.real K := by
    unfold G Measure.real
    rw [measure_sdiff_null (W.jump_countable.measure_zero volume)]
  have h := grid_one (T:=fun n => blocked (x n) (N n) (a n) (b n) β (B n))
    (scale_grow W) ms fin p (fun h hh m hm => by
      obtain ⟨z,hz,l⟩ := lists h hh.1
      exact blocked_stable lo hi pb (sub hh.1).2 (sub hh.1).1
        (not_not.mp hh.2) hz (Eventually.of_forall l) hm)
    (r:=r) (by rwa [e])
  filter_upwards [h] with n hn
  rw [div_lt_iff₀ log_two_pos]
  simpa only [scale,size,div_div_eq_mul_div,mul_div_right_comm] using hn

end

variable (m : Mode) (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D)

include W band lo hi

theorem Mode.F_upper (f : FullFormat C) {β r : ℝ} (pb : 0 < β)
    {B : ℕ → Finset ℂ} (cap : ∀ n, (B n).card ≤ s)
    {K : Set ℝ} (c : IsCompact K) (sub : K ⊆ W.band ∩ Set.Ioo A D)
    (lists : ∀ h ∈ K, ∃ z : ℕ → ℚ, ShadowValue W h z ∧ ∀ n, (z n:ℂ) ∈ B n)
    (lt : r < volume.real K) :
    m.F U k C x N a b s β ≤ ((D-A)/Real.log 2 - r/Real.log 2)^k := by
  have t := ((levels_lim W band lo hi).sub_const (r/Real.log 2)).pow k
  refine le_of_tendsto_of_tendsto (m.F_lim W band _ _ _ _) t ?_
  filter_upwards [band,blocked_lower lo hi c sub lists pb lt,W.grow_pos] with n h bl g
  let L := levels (a n) (b n)
  let E := blocked (x n) (N n) (a n) (b n) β (B n)
  have e : E ⊆ L := filter_subset _ _
  have le := Finset.card_le_card e
  have u : best s (m.count k C (x n) (N n) (a n) (b n) β) ≤ (L.card-E.card)^k :=
    (best_le _ (cap n)).trans ((m.sandwich k C (B n) h pb.le).2.trans
      (exactCount_le_unblocked k f _ _ _ _ _ _))
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u) (pow_pos g k).le)
  rw [Nat.cast_pow,← div_pow]
  refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) g.le) ?_ k
  rw [Nat.cast_sub le,sub_div]
  exact sub_le_sub_left bl.le _

theorem Mode.inner_lower {s : ℕ} (k : ℕ) (hk : 0 < k) (C : Format) (S : ℝ → ℝ → Prop)
    (ai : ∀ {β : ℕ → ℝ} {B : ℕ → Finset ℂ}, (∀ n, 0 < β n) →
      Tendsto β (U : Filter ℕ) (𝓝 0) → (∀ n, (B n).card ≤ s) →
      ∀ᵐ v ∂volume, v ∈ cube k (W.G S) → Samples U C B β x N (W.q ∘ v)) :
    (volume.real (W.G S ∩ Set.Ioo A D) / Real.log 2)^k ≤ m.inner U k C x N a b s := by
  by_contra! bad
  obtain ⟨r,lt,gt⟩ := exists_between bad
  obtain ⟨β,B,hb,tb,hc,e⟩ := m.low_witness W band lt
  have l := level_lower W (k:=k) hk lo hi tb
    ((W.G_measurable S).inter measurableSet_Ioo) (fun y h => ⟨h.2,h.1.1,h.1.2.2⟩)
    (by
      filter_upwards [ai hb tb hc] with v hv
      exact fun h => hv (fun i => (h i).1)) gt
  obtain ⟨_,u,v⟩ := (l.and e).exists
  exact u.not_ge v.le


theorem Mode.outer_upper (k : ℕ) (f : FullFormat C)
    (left : W.h₀ ≤ A) (ad : A ≤ D) (right : D ≤ W.θ) (cm : Common W S) :
    (⨅ s, m.inner U k C x N a b s) ≤
      (volume.real (W.G S ∩ Set.Ioo A D) / Real.log 2)^k := by
  let E := W.removed S ∩ Set.Ioo A D
  let G := W.G S ∩ Set.Ioo A D
  have split : volume.real G + volume.real E = D-A := W.volume_split S left ad right
  have sub : E ⊆ W.band := Set.inter_subset_left.trans (W.removed_subset S)
  have fin : volume E ≠ ⊤ := measure_ne_top_of_subset sub W.band_finite
  have ms : MeasurableSet E := (W.removed_open S).measurableSet.inter measurableSet_Ioo
  have bound : BddBelow (Set.range (m.inner U k C x N a b)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact m.inner_nonneg W band _ _ _
  have eps (δ : ℝ) (p : 0 < δ) :
      (⨅ s, m.inner U k C x N a b s) ≤ ((volume.real G + 2*δ)/Real.log 2)^k := by
    obtain ⟨K,hK,c,l⟩ := compact_loss ms fin p
    obtain ⟨s,B,hc,lists⟩ := cm.finite_list (hK.trans Set.inter_subset_left) c
    refine (ciInf_le bound s).trans ?_
    apply le_of_tendsto (m.inner_lim W band k s C)
    filter_upwards [self_mem_nhdsWithin] with β hb
    have cap := m.F_upper W band lo hi (k:=k) f hb hc c
      (fun _ y => ⟨sub (hK y),(hK y).2⟩) lists (sub_lt_self _ p)
    refine cap.trans (pow_le_pow_left₀ ?_ ?_ k)
    · rw [← sub_div]
      have u := measureReal_mono (μ:=volume) hK fin
      exact div_nonneg (by linarith [show 0 ≤ volume.real G from measureReal_nonneg])
        log_two_pos.le
    · rw [← sub_div]
      rw [measureReal_sdiff hK c.measurableSet fin] at l
      exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
  have t := (((tendsto_const_nhds (x:=volume.real G)).add
    ((tolerance_lim (le_refl atTop)).const_mul 2)).div_const (Real.log 2)).pow k
  rw [mul_zero,add_zero] at t
  exact ge_of_tendsto t (Eventually.of_forall fun n => eps _ (tolerance_pos n))

/-- The two outer limits with the asserted normalization, for either
type of observation together or for the states alone, with or without
the stronger bracketing convention. -/
theorem Mode.minimax (hk : 0 < k) (f : FullFormat C)
    (ad : A < D) (cm : Common W S)
    (ai : ∀ s : ℕ, ∀ {β : ℕ → ℝ} {B : ℕ → Finset ℂ}, (∀ n, 0 < β n) →
      Tendsto β (U : Filter ℕ) (𝓝 0) → (∀ n, (B n).card ≤ s) →
      ∀ᵐ v ∂volume, v ∈ cube k (W.G S) → Samples U C B β x N (W.q ∘ v)) :
    (∀ s : ℕ, Tendsto (m.F U k C x N a b s) (𝓝[>] 0)
      (𝓝 (m.inner U k C x N a b s))) ∧
    Tendsto (m.inner U k C x N a b) atTop
      (𝓝 ((volume.real (W.G S ∩ Set.Ioo A D) / Real.log 2)^k)) := by
  have left := ends_mono W (bit_min_lim W) lo (band.mono fun _ h => h.1)
  have right := ends_mono W hi (bit_end_lim W) (band.mono fun _ h => h.2.2)
  refine ⟨fun _ => m.inner_lim W band _ _ _,?_⟩
  have t := m.outer_lim W band k C
  have l := ge_of_tendsto t (Eventually.of_forall
    (fun s => m.inner_lower W band lo hi k hk C S (ai s)))
  rw [le_antisymm (m.outer_upper W band lo hi k f left ad.le right cm) l] at t
  exact t


end Finite
end Crossings
