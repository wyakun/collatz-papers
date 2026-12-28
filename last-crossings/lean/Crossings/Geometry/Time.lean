module
public import Crossings.Geometry.TimeClass
public import Crossings.Geometry.Volume

/-! The surviving time set and its measure, Corollary 4.4. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


namespace Window
variable (W : Window U H J x)
include W
variable {a b : ℝ} {C : ℝ → ℝ → Prop} {L : Family}

theorem rise_le (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) :
    W.p b - low W.p a b ≤ Real.log (3/2) * (b-a) := by
  obtain ⟨t,ht,h⟩ := low_mem W.p_cont hab
  rw [h]
  exact (W.p_slope (ha.trans ht.1) ht.2 hb).2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ht.1) log_rate_pos.le)

theorem gaps_le (ha : 0 ≤ a) (hb : b ≤ W.T) (P : Packed C a b L) :
    gaps W.p a b L ≤ Real.log (3/2) * (b-a-len L) := by
  induction L generalizing a with
  | nil =>
    rw [gaps,len_nil,sub_zero]
    exact W.rise_le ha P.le hb
  | cons q L ih =>
    obtain ⟨l,r⟩ := q
    rw [Packed] at P
    have le := P.2.2.2.le.trans hb
    have m := ih ((ha.trans P.1).trans P.2.1) P.2.2.2
    have n := W.rise_le ha P.1 (P.2.1.trans le)
    rw [gaps,len_cons]
    linarith

theorem packed_len_bound (budget : Budget W.p W.T C W.p)
    (ha : 0 ≤ a) (hb : b ≤ W.T) (pos : 0 < low W.p a b) (P : Packed C a b L) :
    Real.log 3 * len L ≤ W.p a + Real.log (3/2) * (b-a) := by
  have h := budget _ _ ha P.le hb pos _ P
  have g := W.gaps_le ha hb P
  rw [log_rate] at g ⊢
  linarith

theorem class_bound (budget : Budget W.p W.T C W.p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) (pos : 0 < low W.p a b)
    {K : Set ℝ} (sub : K ⊆ Icc a b) (meas : MeasurableSet K) (cov : ClassCover C K) :
    Real.log 3 * volume.real K ≤ W.p a + Real.log (3/2) * (b-a) := by
  obtain ⟨D,hD,hm,rel⟩ := cov
  apply le_of_pos_loss (k := Real.log 3)
  intro ε he
  obtain ⟨M,P,hM⟩ := cover_packed hab sub meas hD hm rel he
  have m := W.packed_len_bound budget ha hb pos (P.mono (fun _ _ _ _ _ h => h.1))
  have f : volume (covered M) ≠ ⊤ := measure_ne_top_of_subset (covered_sub M) (isCompact_closedCovered M).measure_lt_top.ne
  have hh := le_measureReal_sdiff (μ := volume) (s₁ := K) f
  rw [P.covered_eq_len] at hh
  linarith [mul_le_mul_of_nonneg_left (hh.trans hM) log_three_pos.le]

theorem times_bound (budget : Budget W.p W.T C W.p) (classes : TimeClasses W.T C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) (pos : 0 < low W.p a b) :
    (b-a)*Real.log 2 - W.p a ≤ Real.log 3 * volume.real (times W.T C) := by
  let K := Ioo a b ∩ discarded W.T C
  have meas : MeasurableSet K := measurableSet_Ioo.inter classes.discarded_measurable
  obtain ⟨D,hD,hm,hrel⟩ := classes.discarded_cover
  have cov : ClassCover C K := ⟨D,inter_subset_right.trans_eq hD,hm,hrel⟩
  have m := W.class_bound budget ha hab hb pos
    (inter_subset_left.trans Ioo_subset_Icc_self) meas cov
  rw [log_rate] at m
  have sub : Ioo a b \ discarded W.T C ⊆ times W.T C :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo ha hb)
  have f := measure_ne_top_of_subset (times_subset W.T C) (by simp [Real.volume_Ioo] :
    volume (Ioo 0 W.T) ≠ ⊤)
  have l := measureReal_mono sub f
  have e := measureReal_inter_add_sdiff (s := Ioo a b) (μ := volume) classes.discarded_measurable
    (by simp [Real.volume_Ioo])
  rw [Real.volume_real_Ioo_of_le hab] at e
  change volume.real K + _ = _ at e
  linarith [mul_le_mul_of_nonneg_left l log_three_pos.le,
    congrArg (fun x : ℝ => Real.log 3 * x) e]

theorem times_zero_min (budget : Budget W.p W.T C W.p) (classes : TimeClasses W.T C)
    (h : W.h₀ = 0) :
    W.θ ≤ (gamma-1) * Real.log 3 * volume.real (times W.T C) := by
  have p := sub_pos.mpr gamma_range.1
  apply le_of_pos_loss (k := gamma)
  intro ε he
  by_cases m : ε < W.θ
  · have hh : ε ∈ W.band := ⟨h.trans_lt he,m⟩
    have low := W.low_q hh (W.q_mem ε).2 le_rfl
    have d := W.times_bound budget classes (W.q_mem ε).1 (W.q_mem ε).2 le_rfl (low.symm ▸ he)
    have g := (W.p_slope (W.q_mem ε).1 (W.q_mem ε).2 le_rfl).2
    rw [W.p_q hh] at d g
    rw [log_rate,← gamma_log_two] at g
    unfold θ
    linarith [mul_le_mul_of_nonneg_left d p.le]
  · have pos := mul_nonneg (mul_nonneg p.le log_three_pos.le)
      (measureReal_nonneg (μ := volume) (s := times W.T C))
    linarith [mul_le_mul_of_nonneg_right gamma_range.1.le he.le]

theorem times_measure (budget : Budget W.p W.T C W.p) (classes : TimeClasses W.T C)
    {ε : ℝ} (duration : W.T = 1) (init : W.p₀ ≤ (1-ε)*Real.log 2)
    (terminal : ε*Real.log 2 ≤ W.θ) : ε/gamma ≤ volume.real (times W.T C) := by
  rw [div_le_iff₀ (zero_lt_one.trans gamma_range.1)]
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [mul_assoc,gamma_log_two]
  rcases W.h₀_nonneg.eq_or_lt with zero|pos
  · have v := W.times_zero_min budget classes zero.symm
    have e := mul_le_mul_of_nonneg_right (show gamma-1 ≤ 1 by linarith [gamma_range.2])
      (mul_nonneg log_three_pos.le (measureReal_nonneg (μ := volume) (s := times W.T C)))
    linarith
  · have v := W.times_bound budget classes (le_refl 0) W.T_nonneg le_rfl pos
    rw [W.p_zero,sub_zero] at v
    linarith [congrArg (fun t : ℝ => t * Real.log 2) duration]

end Window
end Crossings.Geometry
