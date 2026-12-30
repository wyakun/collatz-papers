module

public import Energy.Increment.Extrema

@[expose] public section

/-! Near either extremum of the linear statistic the centered second
moment stays bounded. The coefficient of the distance to the extremum
grows only linearly with the starting level. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Finset
noncomputable section

def spreadAt (p : ℕ → Row) (k : ℕ) (s u : ℝ) :=
  extremum p k s - s*phaseMean p k u

variable {p : ℕ → Row} {s : ℝ}

lemma spread_nn (hp : Family p) (k : ℕ) (s u : ℝ) :
    0 ≤ spreadAt p k s u := sub_nonneg.mpr (extremum_ge hp k s u)

lemma choose_t (k : ℕ) (x : ℝ) :
    ∃ t, safe k t ∧ 2*boxSize k*t*x = |x| ∧ ∀ y : ℝ, 2*boxSize k*t*y ≤ |y| := by
  have hh : 0 < 2*boxSize k := mul_pos (by norm_num) (boxSize_pos k)
  rcases le_total 0 x with hx|hx
  · refine ⟨(2*boxSize k)⁻¹,?_,?_,fun y => ?_⟩
    · rw [safe,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
    · rw [mul_inv_cancel₀ hh.ne',one_mul,abs_of_nonneg hx]
    rw [mul_inv_cancel₀ hh.ne',one_mul]
    exact le_abs_self _
  refine ⟨-(2*boxSize k)⁻¹,?_,?_,fun y => ?_⟩
  · rw [safe,abs_neg,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  · rw [mul_neg,mul_inv_cancel₀ hh.ne',neg_one_mul,abs_of_nonpos hx]
  rw [mul_neg,mul_inv_cancel₀ hh.ne',neg_one_mul]
  exact neg_le_abs _

lemma bias_step {e : ℕ → ℝ} (hp : Family p) (h : Transfer e p)
    (k : ℕ) (hs : |s| = 1) {R : ℝ}
    (hh : ∀ u, |secondBias p k u| ≤ R + 2*boxSize k*spreadAt p k s u)
    (u : ℝ) :
    |secondBias p (k+1) u| ≤ (R+4*boxSize (k+1)*e k) + 2*boxSize (k+1)*spreadAt p (k+1) s u := by
  obtain ⟨t,ht,ht',ht''⟩ := choose_t (k+1) (secondBias p (k+1) u)
  obtain ⟨v,hv⟩ := (h k s t hs ht).1 u
  have hb := boxSize_pos (k+1)
  have ha := mul_le_mul_of_nonneg_left hv hb.le
  have hr := (hh v).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (boxSize_mono k.le_succ)
      (by norm_num : (0:ℝ) ≤ 2)) (spread_nn hp k s v)) _)
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (move_extremum hp h k hs)).1 hb.le
  unfold curve at ha
  unfold spreadAt at hr ⊢
  linarith only [ht',ht'' (secondBias p k v),ha,hr,hm]

def charge (e : ℕ → ℝ) (k : ℕ) := 8*(rangeSlope+3)*(|e k| * scale k^1)

lemma charge_nn (e : ℕ → ℝ) (k : ℕ) : 0 ≤ charge e k := by
  have hr := rangeSlope_pos
  have hs := scale_pos k
  unfold charge
  positivity

lemma charge_bound {e : ℕ → ℝ} {k : ℕ} (he : 0 ≤ e k) : 4*boxSize (k+1)*e k ≤ charge e k := by
  have hs : scale (k+1) ≤ 2*scale k := by unfold scale;push_cast;linarith
  have hr := rangeSlope_pos
  rw [boxSize,charge,abs_of_nonneg he,pow_one]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (rangeSlope+3)*e k by positivity)]

theorem second_near_extremum (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ k s u, |s| = 1 →
      |secondBias p k u| ≤ C + 2*boxSize k*spreadAt p k s u := by
  obtain ⟨e,he,he',h⟩ := transfers hm hP
  have hc : Summable (charge e) := (he.weighted 1).mul_left _
  refine ⟨boxSize 0^2 + ∑' j, charge e j,
    add_nonneg (sq_nonneg _) (tsum_nonneg (charge_nn _)),fun p hp k s u hs => ?_⟩
  have hh (l : ℕ) (v : ℝ) : |secondBias p l v| ≤
      (boxSize 0^2 + ∑ j ∈ range l, charge e j) + 2*boxSize l*spreadAt p l s v := by
    induction l generalizing v with
    | zero =>
      simp only [range_zero,sum_empty,add_zero]
      apply (secondBias_bound hp 0 v).trans
      rw [Nat.cast_zero,add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith [boxSize_pos 0]) (spread_nn hp _ _ _))
    | succ l ih =>
      apply (bias_step hp (h p hp) l hs ih v).trans
      rw [sum_range_succ]
      linarith only [charge_bound (he' l)]
  exact (hh k u).trans (by
    linarith only [hc.sum_le_tsum (range k) (fun i _ => charge_nn e i)])

theorem mean_bound (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ k u, |phaseMean p k u| ≤ C := by
  obtain ⟨e,he,h⟩ := stabilized hm hP
  obtain ⟨C,hC,hc⟩ := he 0
  have hv (k : ℕ) : e k ≤ C := (le_abs_self _).trans (by simpa using hc k)
  refine ⟨2+2*C,by positivity,fun p hp k u => ?_⟩
  have hh := (h p hp).2
  have ha := (hh 0).trans (hv 0)
  rw [shiftAt_zero hp,zero_sub,abs_neg] at ha
  have hb := (hh k).trans (hv k)
  have ht : |shiftAt p k| ≤ 2*C := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  change |integrate p k (fun v => value k v + phase (u+((k:ℝ)/2-value k v)))| ≤ _
  rw [add]
  apply (abs_add_le _ _).trans
  rw [add_comm (2:ℝ)]
  exact add_le_add ht (abs_int hp k (fun _ => phase_le _))

lemma spread_bound (hp : Family p) (k : ℕ) (hs : |s| = 1) (u : ℝ) :
    spreadAt p k s u ≤ 2*boxSize k := by
  have hv (w : ℝ) : |s*phaseMean p k w| ≤ boxSize k := by
    rw [abs_mul,hs,one_mul]
    apply (phaseMean_bound hp k w).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (scale_pos _).le
  have hh := extremum_le (fun w => (abs_le.mp (hv w)).2)
  rw [spreadAt]
  linarith [(abs_le.mp (hv u)).1]

end
end Energy.Increment.Grid
