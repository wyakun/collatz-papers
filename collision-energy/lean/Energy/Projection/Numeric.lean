module

public import Energy.Projection.Rates

@[expose] public section

/-! An explicit choice in the fractional moment bound, verified by integer powers. -/

namespace Energy.Overlap
noncomputable section
open Real

lemma power31 {x : ℝ} (hx : 0 ≤ x) : (x^(21/31:ℝ))^31 = x^21 := by
  rw [← rpow_mul_natCast hx,show (21/31:ℝ) * (↑(31:ℕ):ℝ) = ↑(21:ℕ) by norm_num,
    rpow_natCast]

theorem parameter :
    let R : ℝ := 108197/100000
    let s : ℝ := 21/31
    R^s * rate s < 1 ∧ 1/log R < 127/10 := by
  dsimp only
  have h₁ : ((108197/100000:ℝ)*9)^(21/31:ℝ) < 3*(1557684/1000000) := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num) h 31
    rw [power31 (by norm_num)] at hh
    norm_num at hh
  have h₂ : (2557684/1000000:ℝ) < 4^(21/31:ℝ) := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h 31
    rw [power31 (by norm_num)] at hh
    norm_num at hh
  constructor
  · have h₃ : 0 < (4:ℝ)^(21/31:ℝ)-1 := by linarith
    rw [rate_formula (by norm_num), rpow_sub_one (by norm_num), rpow_mul (by norm_num),
      show (3:ℝ)^(2:ℝ)=9 by norm_num,← mul_div_assoc,div_lt_iff₀ h₃,one_mul,
      ← mul_div_assoc,← mul_rpow (by norm_num) (by norm_num)]
    linarith
  · have h := le_log_one_add_of_nonneg (by norm_num : 0 ≤ (8197/100000:ℝ))
    rw [show (1:ℝ)+8197/100000=108197/100000 by norm_num] at h
    rw [div_lt_iff₀ (log_pos (by norm_num))]
    linarith

end
end Energy.Overlap

namespace Energy.Overlap
noncomputable section
open Filter Topology Real

theorem bounds_of_limit (hm : Mixing) (hp : PairMoment) {m n : ℕ → ℕ}
    (hd : Tendsto m atTop atTop) (hle : ∀ i, m i ≤ n i) {x : ℝ}
    (hx : Tendsto (fun i => ((m i:ℝ) - (n i:ℝ)*totalVariation (m i) (n i - m i)) /
      log (m i)) atTop (𝓝 x)) {L R s : ℝ} (hL : 4/3 < L) (hR : 1 < R)
    (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * rate s < 1) :
    1/log L ≤ x ∧ x ≤ 1/log R := by
  obtain ⟨B,_,hb⟩ := deficit_rates hm hp hL hR hs hu hr
  have ht : Tendsto (fun i => log (m i)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have he : Tendsto (fun i => B/log (m i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hl := tendsto_const_nhds (x := 1/log L) |>.sub he
  have hh := tendsto_const_nhds (x := 1/log R) |>.add he
  rw [sub_zero] at hl
  rw [add_zero] at hh
  constructor
  · refine le_of_tendsto_of_tendsto hl hx ?_
    filter_upwards [hd.eventually hb,ht.eventually (eventually_gt_atTop 0)] with i h hpos
    have h' := (h (n i-m i)).1
    rw [Nat.sub_add_cancel (hle i)] at h'
    apply le_trans _ (div_le_div_of_nonneg_right h' hpos.le)
    rw [sub_div,div_right_comm (log (m i)),div_self hpos.ne']
  refine le_of_tendsto_of_tendsto hx hh ?_
  filter_upwards [hd.eventually hb,ht.eventually (eventually_gt_atTop 0)] with i h hpos
  have h' := (h (n i-m i)).2
  rw [Nat.sub_add_cancel (hle i)] at h'
  apply le_trans (div_le_div_of_nonneg_right h' hpos.le)
  rw [add_div,div_right_comm (log (m i)),div_self hpos.ne']

theorem limit_point (hm : Mixing) (hp : PairMoment) {m n : ℕ → ℕ}
    (hd : Tendsto m atTop atTop) (hle : ∀ i, m i ≤ n i) {x : ℝ}
    (hx : Tendsto (fun i => ((m i:ℝ) - (n i:ℝ)*totalVariation (m i) (n i - m i)) /
      log (m i)) atTop (𝓝 x)) : 1/log (4/3) ≤ x ∧ x < 127/10 := by
  have h {L : ℝ} (hL : 4/3 < L) := bounds_of_limit hm hp hd hle hx hL
    (by norm_num : (1:ℝ) < 108197/100000) (by norm_num : (1:ℝ)/2 ≤ 21/31)
    (by norm_num) parameter.1
  refine ⟨?_,lt_of_le_of_lt (h (by norm_num : (4:ℝ)/3 < 2)).2 parameter.2⟩
  have ht : ContinuousAt (fun u => 1 / log u) (4/3:ℝ) :=
    continuousAt_const.div (continuousAt_log (by norm_num)) (log_pos (by norm_num)).ne'
  exact le_of_tendsto (ht.continuousWithinAt (s := Set.Ioi _))
    (eventually_mem_nhdsWithin.mono fun _ hL => (h hL).1)

end
end Energy.Overlap
