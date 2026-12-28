module
public import Crossings.Orbit.Packing
public import Crossings.Geometry.Project
public import Crossings.Parameters.Classes

/-! Representative changes, overlaps, and counting consequences of §4. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function MeasureTheory
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u c d : ℝ}

theorem algClass_dates (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.algClass t u ↔ IsAlgebraic W.scale.B (W.S j - W.S i) := by
  have m : IsAlgebraic W.scale.B (W.S (W.date t) - W.S i) :=
    isAlgebraic_algebraMap (A := W.scale.L) (⟨_,W.same_B hi (W.at_date t) li
      (W.date_lim (W.lim_mem hi li))⟩ : W.scale.B)
  have n : IsAlgebraic W.scale.B (W.S (W.date u) - W.S j) :=
    isAlgebraic_algebraMap (A := W.scale.L) (⟨_,W.same_B hj (W.at_date u) lj
      (W.date_lim (W.lim_mem hj lj))⟩ : W.scale.B)
  unfold algClass
  constructor
  · intro h
    convert (h.add m).sub n using 1
    ring
  · intro h
    convert (h.add n).sub m using 1
    ring

/-- The algebraic relation, like the base-field relation, is independent
of the common origin of the prefixes and of both representatives. -/
theorem algClass_origin (o : ℕ → ℕ) (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.algClass t u ↔ IsAlgebraic W.scale.B (W.D o j - W.D o i) := by
  have h : IsAlgebraic W.scale.B (W.X o) :=
    isAlgebraic_algebraMap (A := W.scale.L) (⟨_,W.X_B o⟩ : W.scale.B)
  have g : IsAlgebraic W.scale.B (W.X o)⁻¹ :=
    isAlgebraic_algebraMap (A := W.scale.L) (⟨_,W.scale.B.inv_mem (W.X_B o)⟩ : W.scale.B)
  have e : W.X o * (W.D o j - W.D o i) = W.S j - W.S i := by
    rw [mul_sub,W.D_mul,W.D_mul]
    ring
  rw [W.algClass_dates hi hj li lj,← e]
  exact ⟨fun k => by simpa only [inv_mul_cancel_left₀ (W.X_ne o)] using g.mul k,
    fun k => h.mul k⟩

/-- A fixed affine constant works for every representative of the cut. -/
theorem chart_all_dates {z : W.scale.L} (h : W.Chart c z)
    (hi : Within U J i) (li : Lim U H i (W.q c)) :
    ∃ r : W.scale.K, W.S i = z + W.X i * r.val ∧
      W.X i * (W.N i - r.val) = W.N 0 + z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,k,ne,xs,ss,_⟩ := W.same_word_change (W.at_I c) hi (W.I_lim c) li
  have bn : b.val ≠ 0 := fun e => ne (Subtype.ext e)
  let r := (a+k)/b
  have eq : W.S i = z + W.X i * r.val := by
    rw [ss,ha,xs,mul_assoc]
    change _ = z + _ * (b.val * ((a.val+k.val)/b.val))
    rw [mul_div_cancel₀ _ bn]
    ring
  refine ⟨r,eq,?_⟩
  rw [mul_sub,← sub_add_cancel (W.X i * W.N i) (W.N 0)]
  change W.S i + W.N 0 - W.X i * r.val = _
  rw [eq]
  ring

/-- Overlapping intervals in a connected open set give one unique
constant even if the representatives of all levels are changed. -/
theorem component_constant {A : Set ℝ} (conn : IsConnected A) (op : IsOpen A)
    (sub : A ⊆ W.removed W.Shadow) :
    ∃! z : W.scale.L, ∀ h ∈ A, ∀ i : ℕ → ℕ, Within U J i → Lim U H i (W.q h) →
      ∃ r : W.scale.K, W.S i = z + W.X i * r.val ∧
        W.X i * (W.N i - r.val) = W.N 0 + z := by
  obtain ⟨z,hz⟩ := W.common_component conn sub
  refine ⟨z,fun h hh _ hi li => W.chart_all_dates (hz h hh) hi li,?_⟩
  intro w hw
  have g (h) (hh : h ∈ A) : W.Chart h w := by
    obtain ⟨r,e,_⟩ := hw h hh (W.I h) (W.at_I h) (W.I_lim h)
    exact ⟨r,e⟩
  obtain ⟨a,ha⟩ := conn.1
  have ev : ∀ᶠ b in 𝓝[>] a, b ∈ A := nhdsWithin_le_nhds (op.mem_nhds ha)
  obtain ⟨b,hb,lt⟩ := (ev.and (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a)).exists
  exact W.chart_unique a b (W.removed_subset _ (sub ha)) (W.removed_subset _ (sub hb))
    lt w z (g a ha) (g b hb) (hz a ha) (hz b hb)

theorem slope_weight_increasing (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c < d) :
    -W.slopeTag d v3 - (-W.slopeTag c v3) = (W.q d-W.q c)*log 2 + d-c ∧
    -W.slopeTag c v3 < -W.slopeTag d v3 := by
  have e := W.cuts_three hc hd h.le
  rw [W.R_w] at e
  unfold slopeTag
  constructor
  · linarith
  · linarith [mul_pos (sub_pos.mpr (W.q_strict hc hd h)) log_two_pos]

theorem outside_countable (st : Schlickewei) {D : Set ℝ} (cov : ClassCover W.BClass D) :
    (W.q ⁻¹' D ∩ (W.band \ W.removed W.Shadow)).Countable := by
  obtain ⟨E,sub,_,rel⟩ := cov
  have k (n) : (W.q ⁻¹' E n ∩ (W.band \ W.removed W.Shadow)).Countable :=
    W.class_countable st ⟨inter_subset_right,fun _ h _ g => rel n _ h.1 _ g.1⟩
  apply (countable_iUnion k).mono
  intro h hh
  obtain ⟨n,m⟩ := mem_iUnion.mp (sub hh.1)
  exact mem_iUnion.mpr ⟨n,m,hh.2⟩


/-- Exact ordered enumeration after ignoring degenerate intervals.
This retains endpoints, hence the actual intervening pieces. -/
theorem ordered_family {C : ℝ → ℝ → Prop} (F : Finset Segment)
    (hab : t ≤ u) (adm : ∀ p ∈ F, t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ u ∧ C p.1 p.2)
    (dis : DisjointInteriors F) :
    ∃ L, Packed C t u L ∧ L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ F ∧ p.1 < p.2) ∧
      len L = ∑ p ∈ F, (p.2-p.1) := by
  classical
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],hab,by simp,by simp,by simp⟩
    have less (p) : DisjointInteriors (F.erase p) := by
      intro j hj k hk e
      exact dis j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) e
    by_cases point : ∃ p ∈ F, p.1 = p.2
    · obtain ⟨p,hp,e⟩ := point
      obtain ⟨L,P,n,h,d⟩ := ih _ (Finset.erase_ssubset hp) hab
        (fun _ hj => adm _ (Finset.mem_of_mem_erase hj)) (less p)
      refine ⟨L,P,n,?_,?_⟩
      · intro q
        rw [h,Finset.mem_erase]
        by_cases eq : q = p
        · simp [eq,e]
        · simp [eq]
      · rw [← Finset.add_sum_erase _ _ hp,d,e,sub_self,zero_add]
    obtain ⟨p,hp,first⟩ := Finset.exists_min_image F Prod.fst ne
    have head := adm p hp
    have after : ∀ j ∈ F.erase p, p.2 ≤ j.1 := by
      intro j hj
      obtain ⟨e,m⟩ := Finset.mem_erase.mp hj
      have l := first j m
      have pos : j.1 < j.2 := lt_of_le_of_ne (adm j m).2.1 (fun t => point ⟨j,m,t⟩)
      by_contra! ov
      obtain ⟨a,ja,amin⟩ := exists_between (lt_min ov pos)
      exact disjoint_left.mp (dis p hp j m e.symm)
        ⟨l.trans_lt ja,amin.trans_le (min_le_left _ _)⟩ ⟨ja,amin.trans_le (min_le_right _ _)⟩
    obtain ⟨L,P,n,h,d⟩ := ih _ (Finset.erase_ssubset hp) head.2.2.1
      (fun j hj => ⟨after j hj,(adm _ (Finset.mem_of_mem_erase hj)).2⟩) (less p)
    refine ⟨p::L,⟨head.1,head.2.1,head.2.2.2,P⟩,List.nodup_cons.mpr ⟨?_,n⟩,?_,?_⟩
    · simp [h]
    · intro q
      rw [List.mem_cons,h,Finset.mem_erase]
      by_cases eq : q = p
      · have pos := lt_of_le_of_ne head.2.1 (fun g => point ⟨p,hp,g⟩)
        simp [eq,hp,pos]
      · simp [eq]
    · rw [len_cons,d,← Finset.add_sum_erase _ _ hp]

theorem packing_finset (st : Schlickewei) (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) (tu : t ≤ u) (m : 0 < low W.p t u)
    (F : Finset Segment)
    (adm : ∀ p ∈ F, t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ u ∧ W.BClass p.1 p.2)
    (dis : DisjointInteriors F) :
    ∃ L, Packed W.BClass t u L ∧ L.Nodup ∧ (∀ p, p ∈ L ↔ p ∈ F ∧ p.1 < p.2) ∧
      log 2 * (∑ p ∈ F, (p.2-p.1)) + W.scale.w v2 (W.N j) ≤ W.p t + gaps W.p t u L := by
  obtain ⟨L,P,n,h,e⟩ := ordered_family F tu adm dis
  exact ⟨L,P,n,h,e ▸ W.packing st hi hj li lj m P⟩

/-- The actual image measure, discarding the time gaps at jumps. -/
def rangeMeasure : Measure ℝ := (volume.restrict (W.q '' W.band)).map W.p

/-- The sum of level length and log-two times the actual time range. -/
def combinedMeasure : Measure ℝ :=
  volume.restrict W.band + ENNReal.ofReal (log 2) • W.rangeMeasure

theorem rangeMeasure_apply {A : Set ℝ} (hm : MeasurableSet A) :
    W.rangeMeasure A = volume (W.q '' (A ∩ W.band)) := by
  rw [rangeMeasure,Measure.map_apply W.p_cont.measurable hm,
    Measure.restrict_apply (W.p_cont.measurable hm)]
  congr 1
  ext y
  constructor
  · rintro ⟨ha,h,hb,rfl⟩
    exact ⟨h,⟨by rwa [mem_preimage,W.p_q hb] at ha,hb⟩,rfl⟩
  · rintro ⟨h,⟨ha,hb⟩,rfl⟩
    exact ⟨by rwa [mem_preimage,W.p_q hb],h,hb,rfl⟩

theorem rangeMeasure_finite : IsFiniteMeasure W.rangeMeasure :=
  ⟨by rw [W.rangeMeasure_apply MeasurableSet.univ]; exact lt_top_iff_ne_top.mpr (W.q_image_finite _)⟩

theorem rangeMeasure_atomless : NoAtoms W.rangeMeasure := by
  have := W.rangeMeasure_finite
  have n : NullSingletonClass W.rangeMeasure := by
    refine ⟨fun h => ?_⟩
    rw [W.rangeMeasure_apply (measurableSet_singleton _)]
    exact ((countable_singleton h).mono inter_subset_left).image W.q |>.measure_zero volume
  exact atomless_of_singleton_null W.rangeMeasure

theorem combinedMeasure_apply {A : Set ℝ} (hm : MeasurableSet A) :
    W.combinedMeasure A =
      volume (A ∩ W.band) + ENNReal.ofReal (log 2) * volume (W.q '' (A ∩ W.band)) := by
  rw [combinedMeasure,add_apply,Measure.restrict_apply hm,smul_apply,
    W.rangeMeasure_apply hm]
  rfl

theorem combinedMeasure_finite : IsFiniteMeasure W.combinedMeasure := by
  refine ⟨?_⟩
  rw [W.combinedMeasure_apply MeasurableSet.univ,univ_inter]
  exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨W.band_finite,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (W.q_image_finite _)⟩)

theorem combinedMeasure_atomless : NoAtoms W.combinedMeasure := by
  have := W.combinedMeasure_finite
  have n : NullSingletonClass W.combinedMeasure := by
    refine ⟨fun h => ?_⟩
    rw [W.combinedMeasure_apply (measurableSet_singleton _)]
    have cnt := (countable_singleton h).mono (inter_subset_left (t := W.band))
    rw [cnt.measure_zero volume,(cnt.image W.q).measure_zero volume,mul_zero,zero_add]
  exact atomless_of_singleton_null W.combinedMeasure

theorem combinedMeasure_real {A : Set ℝ} (sub : A ⊆ W.band) (hm : MeasurableSet A) :
    W.combinedMeasure.real A = volume.real A + log 2 * volume.real (W.q '' A) := by
  rw [Measure.real,W.combinedMeasure_apply hm,inter_eq_self_of_subset_left sub,
    ENNReal.toReal_add (measure_ne_top_of_subset sub W.band_finite)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (W.q_image_finite _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal log_two_pos.le]
  rfl

theorem combinedMeasure_bounds {A : Set ℝ} (sub : A ⊆ W.band) (hm : MeasurableSet A) :
    gamma/(gamma-1) * volume.real A ≤ W.combinedMeasure.real A ∧
      W.combinedMeasure.real A ≤ gamma * log 2 * W.rangeMeasure.real A := by
  have h := W.level_le_range sub
  rw [log_rate,← gamma_log_two] at h
  have t : W.rangeMeasure.real A = volume.real (W.q '' A) := by
    rw [Measure.real,W.rangeMeasure_apply hm,inter_eq_self_of_subset_left sub]
    rfl
  rw [W.combinedMeasure_real sub hm,t,div_mul_eq_mul_div,
    div_le_iff₀ (sub_pos.mpr gamma_range.1)]
  constructor <;> linarith

theorem component_mass (st : Schlickewei)
    (ha : W.h₀ ≤ c) (hd : d ≤ W.θ) (lt : c < d) :
    W.combinedMeasure.real (W.removed W.Shadow ∩ Ioo c d) ≤ d ∧
      log 2 * W.rangeMeasure.real (Ioo c d) - c ≤
        W.combinedMeasure.real (W.G W.Shadow ∩ Ioo c d) := by
  have cost := W.levelCost (W.budget st) W.link
  have k := W.removed_mass cost ha lt hd
  rw [sub_zero] at k
  have eq : W.rangeMeasure.real (Ioo c d) = volume.real (W.q '' Ioo c d) := by
    rw [Measure.real,W.rangeMeasure_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (W.interval_band ha hd)]
    rfl
  rw [eq,W.combinedMeasure_real (inter_subset_right.trans (W.interval_band ha hd))
      ((W.removed_open W.Shadow).measurableSet.inter measurableSet_Ioo),
    W.combinedMeasure_real (inter_subset_right.trans (W.interval_band ha hd))
      ((W.G_measurable W.Shadow).inter measurableSet_Ioo)]
  refine ⟨k,?_⟩
  linarith [W.volume_split W.Shadow ha lt.le hd,
    congrArg (fun t : ℝ => log 2 * t) (W.range_split W.Shadow ha hd)]

variable (st : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
include st np

theorem algClass_outside (t : ℝ) :
    (W.q ⁻¹' timeClass W.T W.algClass t ∩ (W.band \ W.removed W.Shadow)).Countable :=
  W.outside_countable st (W.cover_classes st (fun _ h => h.1) (W.split_classes st np t))

theorem algClass_time_null (t : ℝ) :
    volume (timeClass W.T W.algClass t ∩ times W.T W.BClass) = 0 :=
  time_cover_null (W.cover_classes st (fun _ h => h.1) (W.split_classes st np t))

theorem exceptional_outside {b : Set (Parameters.A U)} (hb : b.Countable) :
    {h ∈ W.band \ W.removed W.Shadow |
      IsAlgebraic (Parameters.enlarge (Parameters.wideC W.scale) b)
        (W.vertical (W.q h))}.Countable := by
  have cov : ClassCover W.BClass {t ∈ Icc 0 W.T | IsAlgebraic
      (Parameters.enlarge (Parameters.wideC W.scale) b) (W.vertical t)} :=
    W.cover_classes st (fun _ h => h.1) (W.exceptional_intercepts st np hb)
  apply (W.outside_countable st cov).mono
  intro y h
  exact ⟨⟨W.q_mem y,h.2⟩,h.1⟩

end Crossings.Geometry.Window
