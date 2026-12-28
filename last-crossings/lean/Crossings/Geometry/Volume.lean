module
public import Crossings.Geometry.Budget
public import Crossings.Geometry.Cover
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Measuring the surviving levels and the actual range of their crossing times. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {S : ℝ → ℝ → Prop} {a b δ : ℝ} {L : Family} {A : Set ℝ}

theorem le_of_pos_loss {u v k : ℝ} (h : ∀ ε : ℝ, 0 < ε → u ≤ v+k*ε) : u ≤ v := by
  have m : Tendsto (fun ε : ℝ => v + k*ε) (𝓝[>] 0) (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul k))
  apply ge_of_tendsto m
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

namespace Window
variable (W : Window U H J x)
include W

theorem p_q_image (sub : A ⊆ W.band) : W.p '' (W.q '' A) = A := by
  rw [image_image]
  exact image_congr (fun _ h => W.p_q (sub h)) |>.trans (image_id A)

theorem crossing_lipschitz (sub : A ⊆ W.band) :
    LipschitzOnWith (Real.log (3/2)).toNNReal W.p (W.q '' A) := by
  apply LipschitzOnWith.of_le_add_mul' (Real.log (3/2))
  rintro _ ⟨d,hd,rfl⟩ _ ⟨c,hc,rfl⟩
  rw [W.p_q (sub hc),W.p_q (sub hd)]
  rcases le_total c d with h|h
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (W.q_mono h))]
    linarith [W.q_gain (sub hc) (sub hd) h]
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg log_rate_pos.le dist_nonneg))

theorem level_le_range (sub : A ⊆ W.band) :
    volume.real A ≤ Real.log (3/2) * volume.real (W.q '' A) := by
  have est := (W.crossing_lipschitz sub).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real,W.p_q_image sub,ENNReal.rpow_one] at est
  have fin := ENNReal.mul_ne_top (ENNReal.coe_ne_top : (↑(Real.log (3/2)).toNNReal : ENNReal) ≠ ⊤)
    (W.q_image_finite A)
  have e := ENNReal.toReal_mono fin est
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,Real.coe_toNNReal _ log_rate_pos.le] at e
  exact e

theorem volume_split (S : ℝ → ℝ → Prop) (ha : W.h₀ ≤ a) (hab : a ≤ b) (hb : b ≤ W.θ) :
    volume.real (W.G S ∩ Ioo a b) + volume.real (W.removed S ∩ Ioo a b) = b-a := by
  let E := W.G S ∩ Ioo a b
  let F := W.removed S ∩ Ioo a b
  have sub : E ∪ F ⊆ Ioo a b := union_subset inter_subset_right inter_subset_right
  have dis : Disjoint E F := (W.G_disjoint S).mono inter_subset_left inter_subset_left
  have cnt : (Ioo a b \ (E ∪ F)).Countable := by
    apply (W.G_countable_loss S).mono
    rintro t ⟨ht,hn⟩
    exact ⟨W.interval_band ha hb ht,fun h => hn (h.imp (fun m => ⟨m,ht⟩) (fun m => ⟨m,ht⟩))⟩
  have e : MeasurableSet E := (W.G_measurable S).inter measurableSet_Ioo
  have f : MeasurableSet F := (W.removed_open S).measurableSet.inter measurableSet_Ioo
  have n : volume.real (Ioo a b \ (E ∪ F)) = 0 := by rw [Measure.real,cnt.measure_zero,ENNReal.toReal_zero]
  have fin : volume (Ioo a b) ≠ ⊤ := by simp [Real.volume_Ioo]
  rw [measureReal_sdiff sub (e.union f) fin,Real.volume_real_Ioo_of_le hab,
    measureReal_union dis f (measure_ne_top_of_subset inter_subset_right fin)
      (measure_ne_top_of_subset inter_subset_right fin)] at n
  exact (sub_eq_zero.mp n).symm

theorem range_split (S : ℝ → ℝ → Prop) (ha : W.h₀ ≤ a) (hb : b ≤ W.θ) :
    volume.real (W.q '' (W.G S ∩ Ioo a b)) + volume.real (W.q '' (W.removed S ∩ Ioo a b)) =
      volume.real (W.q '' Ioo a b) := by
  let E := W.G S ∩ Ioo a b
  let F := W.removed S ∩ Ioo a b
  have sub : W.q '' E ∪ W.q '' F ⊆ W.q '' Ioo a b :=
    union_subset (image_mono inter_subset_right) (image_mono inter_subset_right)
  have dis : Disjoint (W.q '' E) (W.q '' F) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have e := W.q_strict.injOn (W.interval_band ha hb hy.2) (W.interval_band ha hb hx.2) eq
    exact hx.1.2.1 (e ▸ hy.1)
  have cnt : (W.q '' Ioo a b \ (W.q '' E ∪ W.q '' F)).Countable := by
    apply ((W.G_countable_loss S).image W.q).mono
    rintro _ ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,⟨W.interval_band ha hb ht,?_⟩,rfl⟩
    exact fun h => hn (h.imp (fun m => ⟨t,⟨m,ht⟩,rfl⟩) (fun m => ⟨t,⟨m,ht⟩,rfl⟩))
  have e : MeasurableSet (W.q '' E) := W.q_image_measurable
    (inter_subset_left.trans (W.G_subset S)) ((W.G_measurable S).inter measurableSet_Ioo)
  have f : MeasurableSet (W.q '' F) := W.q_image_measurable
    (inter_subset_left.trans (W.removed_subset S)) ((W.removed_open S).measurableSet.inter measurableSet_Ioo)
  have n : volume.real (W.q '' Ioo a b \ (W.q '' E ∪ W.q '' F)) = 0 := by
    rw [Measure.real,cnt.measure_zero,ENNReal.toReal_zero]
  rw [measureReal_sdiff sub (e.union f) (W.q_image_finite _),
    measureReal_union dis f (W.q_image_finite _) (W.q_image_finite _)] at n
  exact (sub_eq_zero.mp n).symm

/-- One packing controls the missing level mass and the missing time
mass. Include all initially specified even contributions. -/
theorem exhaust (P : Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M, Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b M ∧
      weight W.e L ≤ weight W.e M ∧
      volume.real (W.removed S ∩ Ioo a b) ≤ len M + ε ∧
      volume.real (W.q '' (W.removed S ∩ Ioo a b)) ≤ len (mapped W.q M) + ε := by
  let V := W.removed S ∩ Ioo a b
  have op : IsOpen V := (W.removed_open S).inter isOpen_Ioo
  have sb : V ⊆ W.band := inter_subset_left.trans (W.removed_subset S)
  have fin := measure_ne_top_of_subset sb W.band_finite
  obtain ⟨A,ha,ca,ba⟩ := compact_loss op.measurableSet fin he
  obtain ⟨B,hb,cb,bb⟩ :=
    compact_loss (W.q_image_measurable sb op.measurableSet) (W.q_image_finite V) he
  have hv : A ∪ W.p '' B ⊆ V := union_subset ha ((image_mono hb).trans_eq (W.p_q_image sb))
  have uv : V ⊆ Icc a b := inter_subset_right.trans Ioo_subset_Icc_self
  obtain ⟨M,Q,hM,w⟩ := pack_fill op P (hv.trans uv) (ca.union (cb.image W.p_cont)) hv
    (w := W.e) (fun _ _ => W.e_nonneg)
  refine ⟨M,Q,w,?_,?_⟩
  · have sub := subset_union_left.trans hM
    have h := measureReal_mono (μ := volume) sub (isCompact_closedCovered M).measure_lt_top.ne
    rw [Q.closedCovered_eq_len] at h
    rw [measureReal_sdiff ha ca.measurableSet fin] at ba
    linarith
  · have sub : B ⊆ closedCovered (mapped W.q M) := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := hb ht
      apply closedCovered_image W.q_mono M
      exact ⟨W.p (W.q u),hM (Or.inr ⟨W.q u,ht,rfl⟩),congrArg W.q (W.p_q (sb hu))⟩
    have map := Q.map W.q_mono (D := fun _ _ => True) (fun _ _ _ _ => trivial)
    have h := measureReal_mono (μ := volume) sub (isCompact_closedCovered _).measure_lt_top.ne
    rw [map.closedCovered_eq_len] at h
    rw [measureReal_sdiff hb cb.measurableSet (W.q_image_finite V)] at bb
    linarith

theorem removed_mass (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ) :
    volume.real (W.removed S ∩ Ioo a b) +
      Real.log 2 * volume.real (W.q '' (W.removed S ∩ Ioo a b)) ≤ b-δ := by
  apply le_of_pos_loss (k := 1 + Real.log 2)
  intro ε he
  obtain ⟨M,P,_,l,r⟩ := W.exhaust (S := S) (a := a) (b := b) (L := []) hab.le he
  linarith [cost _ _ ha hab.le hb _ P,mul_le_mul_of_nonneg_left r log_two_pos.le]

theorem range_gain (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ) :
    (volume.real (W.q '' Ioo a b) - (a-δ) / Real.log 2)/gamma ≤
      volume.real (W.q '' (W.G S ∩ Ioo a b)) := by
  have m := W.removed_mass cost ha hab hb
  have v := W.volume_split S ha hab.le hb
  have r := W.range_split S ha hb
  have u := W.level_le_range (inter_subset_left.trans (W.G_subset S) :
    W.G S ∩ Ioo a b ⊆ W.band)
  rw [log_rate,← gamma_log_two] at u
  rw [div_le_iff₀ (zero_lt_one.trans gamma_range.1),sub_le_comm,le_div_iff₀ log_two_pos]
  linarith [congrArg (fun x : ℝ => x * Real.log 2) r]

theorem speed_gain (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ) {σ : ℝ} (hs : 1 ≤ σ)
    (speed : W.Speed S σ) :
    (b-δ)/σ - (a-δ) ≤ volume.real (W.G S ∩ Ioo a b) := by
  have pos := zero_lt_one.trans_le hs
  have bound : σ * volume.real (W.removed S ∩ Ioo a b) ≤ (σ-1)*(b-δ) := by
    apply le_of_pos_loss (k := σ)
    intro ε he
    obtain ⟨M,P,_,l,_⟩ := W.exhaust (S := S) (a := a) (b := b) (L := []) hab.le he
    have h := (W.speed_sum speed P).trans
      (mul_le_mul_of_nonneg_left (cost _ _ ha hab.le hb _ P) (sub_nonneg.mpr hs))
    linarith [mul_le_mul_of_nonneg_left l pos.le]
  rw [sub_le_iff_le_add,div_le_iff₀ pos]
  linarith [congrArg (fun x : ℝ => σ * x) (W.volume_split S ha hab.le hb)]

theorem level_gain_packed (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ)
    (P : Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L) :
    (b-δ)/gamma - (a-δ) + Real.log 2 * weight W.e L ≤ volume.real (W.G S ∩ Ioo a b) := by
  have pos := zero_lt_one.trans gamma_range.1
  have bound : gamma * (volume.real (W.removed S ∩ Ioo a b) + Real.log 2 * weight W.e L)
      ≤ (gamma-1)*(b-δ) := by
    apply le_of_pos_loss (k := gamma)
    intro ε he
    obtain ⟨M,Q,w,l,_⟩ := W.exhaust P he
    have h := (W.e_sum Q).trans_le
      (mul_le_mul_of_nonneg_left (cost _ _ ha hab.le hb _ Q) (sub_nonneg.mpr gamma_range.1.le))
    linarith [mul_le_mul_of_nonneg_left l pos.le,
      mul_le_mul_of_nonneg_left w (mul_pos pos log_two_pos).le]
  rw [← le_sub_iff_add_le,sub_le_iff_le_add,div_le_iff₀ pos]
  linarith [congrArg (fun x : ℝ => gamma*x) (W.volume_split S ha hab.le hb)]

theorem weight_le_cap (P : Packed (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L) :
    weight W.e L ≤ W.cap S a b := by
  refine le_csSup ⟨W.e a b,?_⟩ ⟨L,P,rfl⟩
  rintro _ ⟨M,Q,rfl⟩
  exact Q.weight_le (fun _ _ => W.e_nonneg) W.e_add

theorem cap_nonneg (S : ℝ → ℝ → Prop) (hab : a ≤ b) : 0 ≤ W.cap S a b :=
  W.weight_le_cap (S := S) (a := a) (b := b) (L := []) hab

theorem e_le_cap {c d : ℝ} (le : c ≤ d) (sub : Icc c d ⊆ W.removed S ∩ Ioo a b) :
    W.e c d ≤ W.cap S a b := by
  have hl := (sub (left_mem_Icc.mpr le)).2.1.le
  have hr := (sub (right_mem_Icc.mpr le)).2.2.le
  have p : Packed (fun u v => Icc u v ⊆ W.removed S ∩ Ioo a b) a b [(c,d)] :=
    ⟨hl,le,sub,hr⟩
  simpa using W.weight_le_cap p

theorem level_gain (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ) :
    (b-δ)/gamma - (a-δ) + Real.log 2 * W.cap S a b ≤ volume.real (W.G S ∩ Ioo a b) := by
  rw [← le_sub_iff_add_le',mul_comm,← le_div_iff₀ log_two_pos]
  refine csSup_le ⟨0,[],hab.le,rfl⟩ ?_
  rintro _ ⟨L,P,rfl⟩
  rw [le_div_iff₀ log_two_pos,mul_comm,le_sub_iff_add_le']
  exact W.level_gain_packed cost ha hab hb P

theorem basic_gain (cost : W.LevelCost S δ)
    (ha : W.h₀ ≤ a) (hab : a < b) (hb : b ≤ W.θ) :
    (b-δ)/gamma - (a-δ) ≤ volume.real (W.G S ∩ Ioo a b) :=
  (le_add_of_nonneg_right (mul_nonneg log_two_pos.le (W.cap_nonneg S hab.le))).trans
    (W.level_gain cost ha hab hb)

theorem equality_conditions (cost : W.LevelCost S 0)
    (ha : W.h₀ = 0) (hb : 0 < b) (endpt : b ≤ W.θ)
    (eq : volume.real (W.G S ∩ Ioo 0 b) = b/gamma) :
    volume.real (W.removed S ∩ Ioo 0 b) = (1-1/gamma)*b ∧
      ∀ c d, c ≤ d → Icc c d ⊆ W.removed S ∩ Ioo 0 b → W.e c d = 0 := by
  constructor
  · have m := W.volume_split S ha.le hb.le endpt
    rw [eq] at m
    linarith [show (1-1/gamma)*b = b-b/gamma by ring]
  · intro c d h sub
    have m := W.level_gain cost ha.le hb endpt
    rw [eq,sub_zero,sub_self,sub_zero] at m
    apply le_antisymm _ (W.e_nonneg h)
    apply (W.e_le_cap h sub).trans
    apply nonpos_of_mul_nonpos_right _ log_two_pos
    linarith

end Window
end Crossings.Geometry
