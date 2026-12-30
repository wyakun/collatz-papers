module

public import Energy.Increment.TiltMean
public import Energy.Increment.Rate

@[expose] public section

/-! A sign criterion for the extreme discrepancy. Average the upper
limits at the break points against an independent cell to get an
additional half lattice step in the lower bound. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Finset Filter Topology
noncomputable section

variable {p : ℕ → Row}

lemma phase_pair (x : ℝ) : phase x + phase (-x) ≤ 3/2 := by
  have he : (-x)/(3/2) = -(x/(3/2)) := by ring
  unfold phase
  rw [he]
  by_cases h : Int.fract (x/(3/2)) = 0
  · rw [Int.fract_neg_eq_zero.mpr h,h]
    norm_num
  rw [Int.fract_neg h]
  linarith

lemma swap (p : ℕ → Row) (k : ℕ) (f : ℕ → Row) :
    integrate p k (fun i => integrate p k (f i)) =
      integrate p k (fun j => integrate p k (fun i => f i j)) := by
  simp only [integrate,rowMean,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  congr 2
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

lemma pair_bound (hp : Family p) (k : ℕ) :
    integrate p k (fun i => integrate p k (fun j => phase (value k j-value k i))) ≤ 3/4 := by
  let f (i j : ℕ) := phase (value k j-value k i)
  have hv (i j : ℕ) : f i j + f j i ≤ 3/2 := by
    unfold f
    simpa only [neg_sub] using phase_pair (value k j-value k i)
  have he : integrate p k (fun i => integrate p k (fun j => f i j+f j i)) ≤ 3/2 :=
    (mono hp (fun i => (mono hp (fun j => hv i j)).trans_eq (const hp k _))).trans_eq
      (const hp k _)
  simp only [add] at he
  change integrate p k (fun i => integrate p k (f i)) ≤ _
  linarith only [he,swap p k f]

lemma mean_top (hp : Family p) (k : ℕ) :
    shiftAt p k+3/4 ≤ extremum p k 1 := by
  have he : integrate p k (fromLeft p k) ≤ extremum p k 1 :=
    (mono hp (fromLeft_le hp k)).trans_eq (const hp k _)
  unfold fromLeft at he
  simp only [sub,add,const hp] at he
  have hh : shiftAt p k = integrate p k (value k) := rfl
  rw [hh]
  linarith only [pair_bound hp k,he]

lemma mean_bottom (hp : Family p) (k : ℕ) :
    shiftAt p k ≤ -extremum p k (-1) := by
  rw [le_neg]
  apply extremum_le
  intro u
  rw [neg_one_mul]
  apply neg_le_neg
  exact mono hp fun v => (stair_bounds k u _).1

lemma plus_center_bound (hp : Family p) (k : ℕ) :
    pdf 0 * (shiftAt p k+5/12) ≤ sidePeak p k 1 := by
  rw [positive_coefficient hp]
  apply mul_le_mul_of_nonneg_left _ (pdf_pos _).le
  exact (show shiftAt p k+5/12 ≤ extremum p k 1-1/3 by
    linarith only [mean_top hp k]).trans (le_max_right _ _)

lemma crest_le {c : ℝ} (hc : c ≤ 1/4) : crest c ≤ 1/2 := by
  have h : c+5/6*stationary c = 5/6 := by
    rw [stationary,max_eq_right (by linarith : 0 ≤ 1-6*c/5)]
    ring
  rw [crest,h,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  have hw : 1-6*c/5 ≤ stationary c := le_max_right _ _
  linarith only [add_one_le_exp (stationary c),hw,hc]

lemma minus_center_bound (hp : Family p) {k : ℕ} (hk : 1/12 ≤ shiftAt p k) :
    sidePeak p k (-1) ≤ pdf 0 * (1/2) := by
  rw [negative_coefficient hp]
  exact mul_le_mul_of_nonneg_left (crest_le (by linarith only [hk,mean_bottom hp k]))
    (pdf_pos _).le

theorem plus_limit_bound (hm : Mixing) (hP : PairMoment) (hp : Family p) :
    pdf 0 * (shift p+5/12) ≤ sideLimit p 1 := by
  exact le_of_tendsto_of_tendsto
    (((converge_mean hm hP hp).add_const (5/12)).const_mul (pdf 0))
    (converge_side hm hP hp abs_one) (Eventually.of_forall (plus_center_bound hp))

theorem minus_limit_bound (hm : Mixing) (hP : PairMoment) (hp : Family p)
    (h : 1/12 < shift p) : sideLimit p (-1) ≤ pdf 0 * (1/2) := by
  apply le_of_tendsto (converge_side hm hP hp (by norm_num : |(-1:ℝ)| = 1))
  exact ((converge_mean hm hP hp).eventually (lt_mem_nhds h)).mono fun _ hk =>
    minus_center_bound hp (le_of_lt hk)

theorem positive_limit (hm : Mixing) (hP : PairMoment) (hp : Family p)
    (h : 1/12 < shift p) :
    sideLimit p (-1) < sideLimit p 1 ∧ limitPeak p = sideLimit p 1 := by
  have hl := (minus_limit_bound hm hP hp h).trans_lt
    (lt_of_lt_of_le (mul_lt_mul_of_pos_left (show (1:ℝ)/2 < shift p+5/12 by linarith)
      (pdf_pos _)) (plus_limit_bound hm hP hp))
  exact ⟨hl,(limit_max hm hP hp).trans (max_eq_left hl.le)⟩

theorem positive_uniform (hm : Mixing) (hP : PairMoment) {a : ℝ} (ha : 1/12 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ p, Family p → a ≤ shift p →
      directed m (height p m) (-1) < directed m (height p m) 1 := by
  obtain ⟨A,_,h⟩ := directed_rate hm hP
  have h0 := mul_pos (pdf_pos 0) (sub_pos.mpr ha)
  have h1 : Tendsto (fun m => 2*A*unit m) atTop (𝓝 0) := by
    simpa only [mul_zero] using unit_vanishes.const_mul (2*A)
  filter_upwards [eventually_gt_atTop 0,h1.eventually (gt_mem_nhds h0)] with m hm0 he
  intro p hp hp'
  have ht := unit_pos hm0
  have h2 := (abs_le.mp (h p hp (-1) (by norm_num) m hm0)).2
  have h3 := (abs_le.mp (h p hp 1 abs_one m hm0)).1
  simp only [div_eq_mul_inv] at h2 h3
  rw [← unit_sq m] at h2 h3
  change _ - sideLimit p (-1)*unit m ≤ _ at h2
  change _ ≤ _ - sideLimit p 1*unit m at h3
  have h4 := mul_le_mul_of_nonneg_right
    (minus_limit_bound hm hP hp (ha.trans_le hp')) ht.le
  have h5 := mul_le_mul_of_nonneg_right (plus_limit_bound hm hP hp) ht.le
  have h6 := mul_le_mul_of_nonneg_left hp' (mul_pos (pdf_pos 0) ht).le
  linarith only [h2,h3,h4,h5,h6,mul_lt_mul_of_pos_right he ht]

theorem shift_eventual (hm : Mixing) (hP : PairMoment) :
    ∀ᶠ d in atTop, 4/5 < shift (weight d) := by
  have ht : Tendsto (fun d => shift (weight d)) atTop (𝓝 (shift tilt)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_zero] using (shift_limit hm hP).tends.norm
  exact ht.eventually (lt_mem_nhds (tilt_shift hm hP))

theorem tilt_peak (hm : Mixing) (hP : PairMoment) :
    pdf 0 * (73/60) < sideLimit tilt 1 := by
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith only [tilt_shift hm hP])
    (pdf_pos 0)) (plus_limit_bound hm hP (.inl rfl))

end
end Energy.Increment.Grid
