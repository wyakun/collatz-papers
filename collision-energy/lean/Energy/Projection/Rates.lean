module

public import Energy.Projection.Fractional
public import Energy.Projection.Penalty
public import Energy.Projection.Refined

@[expose] public section

/-! Explicit lower and upper coefficients for the logarithmic deficit.
First compare the limiting overlap at successive powers of a fixed base. -/

namespace Energy.Overlap
noncomputable section
open Real Filter Topology

lemma tangent {x : ℝ} (hx : 4/3 < x) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ growth u < x^u := by
  have hp : 0 < x := by linarith
  have h1 := HasDerivAt.const_rpow hp (hasDerivAt_id (0:ℝ))
  have h2 := HasDerivAt.const_rpow (show (0:ℝ) < 2 by norm_num) (hasDerivAt_id (0:ℝ))
  have h3 := HasDerivAt.const_rpow (show (0:ℝ) < 2/3 by norm_num) (hasDerivAt_id (0:ℝ))
  have he := (h1.mul (h2.const_sub 2)).sub h3
  simp only [id,rpow_zero,mul_one,one_mul] at he
  have hlog : log 2 + log (2/3) < log x := by
    rw [← log_mul (by norm_num) (by norm_num),show (2:ℝ)*(2/3)=4/3 by norm_num]
    exact log_lt_log (by norm_num) hx
  have hu := he.tendsto_slope_zero_right.eventually (eventually_gt_nhds (by linarith : 0 < log x * (2 - 1) + -log 2 - log (2 / 3)))
  have h0 : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have ht : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 := eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)
  obtain ⟨u,hpos,hlt,hest⟩ := (h0.and (ht.and hu)).exists
  have hy : (2:ℝ)^u < 2 := by
    simpa using rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hlt
  change 0 < u⁻¹ • (x^(0+u)*(2-(2:ℝ)^(0+u))-(2/3:ℝ)^(0+u) -
    (x^(0:ℝ)*(2-(2:ℝ)^(0:ℝ))-(2/3:ℝ)^(0:ℝ))) at hest
  simp only [smul_eq_mul, zero_add, rpow_zero,one_mul] at hest
  refine ⟨u,hpos,hlt,(div_lt_iff₀ (sub_pos.mpr hy)).mpr ?_⟩
  linarith [pos_of_mul_pos_right hest (inv_nonneg.mpr hpos.le)]

lemma choose_base {x u : ℝ} (hx : 1 < x) (hu : 0 < u) (ht : growth u < x^u) :
    ∃ b : ℝ, 1 < b ∧ b^2 * max (growth u) 1 / x^u < 1 := by
  have hp := zero_lt_one.trans hx
  have h : Continuous (fun b : ℝ => b^2 * max (growth u) 1 / x^u) := by
    have hx' : x^u ≠ 0 := by positivity
    fun_prop
  have h1 : 1^2 * max (growth u) 1 / x^u < 1 := by
    rw [one_pow,one_mul,div_lt_one (by positivity)]
    exact max_lt ht (one_lt_rpow hx hu)
  have he : ∀ᶠ b : ℝ in 𝓝[>] 1, b^2 * max (growth u) 1 / x^u < 1 :=
    ((h.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds h1)
  have hh : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b := self_mem_nhdsWithin
  exact (hh.and he).exists

theorem tilted_loss (hp : PairMoment) {x : ℝ} (hx : 4/3 < x) :
    Fast (fun n : ℕ => collision n - overlap (1+n*x^n) n) := by
  obtain ⟨δ,hd,B,hB,hbound⟩ := hp
  let D := 2^(1+δ)/3 * B
  have hD : 0 ≤ D := by unfold D; positivity
  have hq (i : ℕ) : rowMean (i+1) (fun v => off i v ^ (1+δ)) ≤ D :=
    (off_power (by linarith : 1 ≤ 1+δ) i).trans
      (mul_le_mul_of_nonneg_left (hbound i) (by positivity))
  obtain ⟨u,hu,ht,he⟩ := tangent hx
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  obtain ⟨b,hb,hc⟩ := choose_base hx1 hu he
  have hb0 := zero_lt_one.trans hb
  let V := max (growth u) 1
  have hV : 1 ≤ V := le_max_right _ _
  have hV' := zero_lt_one.trans_le hV
  have h1 := Fast.geom (show 0 < b^2 * V / x^u by positivity) hc
  have h2 := (Fast.geom (show 0 < 1/b^δ by positivity)
    ((div_lt_one (by positivity)).mpr (one_lt_rpow hb hd))).const_mul hD
  apply (h1.add h2).linear.of_le
  intro n
  apply total_loss
  intro i hi
  have ha : growth u ^ (i+1) ≤ V ^ n :=
    (pow_le_pow_left₀ (growth_pos ht).le (le_max_left _ _) _).trans
      (pow_le_pow_right₀ hV hi)
  apply (loss_mean (pow_pos hx0 n) (one_le_pow₀ hb.le (n:=n)) hu ht hd i (hq i)).trans
  rw [div_pow (b^2*V),mul_pow,pow_right_comm b 2 n,one_div_pow,
    ← Real.rpow_natCast_mul hx0.le,mul_comm (n:ℝ) u,Real.rpow_mul_natCast hx0.le,
    ← Real.rpow_natCast_mul hb0.le,mul_comm (n:ℝ) δ,Real.rpow_mul_natCast hb0.le]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity :
    0 ≤ (b^n)^2/(x^u)^n)) le_rfl).trans
  exact le_of_eq (by ring)

end
end Energy.Overlap

namespace Energy.Overlap
noncomputable section
open Real Filter Topology

lemma limit_mono : Monotone overlapLimit := by
  intro H K h
  apply ciSup_le
  intro n
  apply le_trans _ (overlap_le_limit K n)
  exact mean_le _ fun v => min_le_min le_rfl
    (mul_le_mul_of_nonneg_right h (tilt_nonneg n v))

theorem lower_powers (hm : Mixing) (hp : PairMoment) {R : ℝ} (hR : 4/3 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      slope*n - B ≤ overlapLimit (R^n) := by
  obtain ⟨x,hx,hr⟩ := exists_between hR
  obtain ⟨q,hq,h1,C,hC,h⟩ := tilted_loss hp hx
  obtain ⟨B,hB,hb⟩ := scalar_uniform hm hp
  have hr' : 1 < R := by linarith
  have hr0 := zero_lt_one.trans hr'
  have ht : Tendsto (fun n : ℕ => 1/R^n + n*(x/R)^n) atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/R)
      ((div_lt_one hr0).mpr hr')
    have hf := tendsto_pow_const_mul_const_pow_of_lt_one 1
      (div_nonneg (show 0 ≤ x by linarith) hr0.le) ((div_lt_one hr0).mpr hr)
    simpa only [one_div_pow,pow_one,add_zero] using he.add hf
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  have hl : 1+n*x^n ≤ R^n := by
    rw [div_pow,← mul_div_assoc,← add_div] at hn
    exact ((div_lt_one (pow_pos hr0 n)).mp hn).le
  apply le_trans _ ((overlap_le_limit _ n).trans (limit_mono hl))
  linarith [abs_le.mp (hb n),(h n).trans (mul_le_of_le_one_right hC
    (pow_le_one₀ hq.le h1.le))]

theorem upper_powers (hm : Mixing) (hp : PairMoment) {R s : ℝ} (hR : 1 < R)
    (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * rate s < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, overlapLimit (R^n) ≤ slope*n + B := by
  obtain ⟨q,K,hq,h1,hK,h⟩ := overlap_stabilizes hp
  obtain ⟨B,hB,hb⟩ := scalar_uniform hm hp
  have hD := slope_pos hm hp
  have hR0 := zero_lt_one.trans hR
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).eventually_lt_const
    (one_div_pos.mpr hR0)
  obtain ⟨l,hl⟩ := hh.exists
  have hx : R*q^l < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hR0).mp hl
  have h₀ : 0 < R^s*rate s := mul_pos (by positivity) (rate_pos (by linarith))
  have hf := Fast.geom h₀ hr
  obtain ⟨u,hu',h₁,A,hA,ha⟩ := (hf.linear.const_mul
    (show 0 ≤ slope*(l:ℝ) by positivity)).add (hf.const_mul hB)
  refine ⟨2*B+2*A+K,by positivity,fun n => ?_⟩
  have hb1 := abs_le.mp (hb (n+l*n))
  have hb2 := abs_le.mp (hb (l*n))
  rw [Nat.cast_add,Nat.cast_mul] at hb1
  rw [Nat.cast_mul] at hb2
  have hE : √(R^n)*q^(n+l*n) ≤ 1 := by
    have h3 := one_le_pow₀ hR.le (n:=n)
    have h4 : √(R^n) ≤ R^n := sqrt_le_iff.mpr ⟨zero_le_one.trans h3,by nlinarith⟩
    apply (mul_le_mul h4 (pow_le_pow_of_le_one hq.le h1.le (Nat.le_add_left _ _))
      (by positivity) (by positivity)).trans
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) hx.le
  have he : overlapLimit (R^n) - overlap (R^n) (n+l*n) ≤ K :=
    (h (R^n) (by positivity) (n+l*n)).2.trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hK hE)
  have hF := fractional_bound hs hu (pow_nonneg hR0.le n) n (l*n)
  rw [← Real.rpow_natCast_mul hR0.le,mul_comm (n:ℝ) s,Real.rpow_mul_natCast hR0.le,
    mul_assoc 2,← mul_pow] at hF
  have hG := (ha n).trans (mul_le_of_le_one_right hA (pow_le_one₀ hu'.le h₁.le))
  linarith [mul_le_mul_of_nonneg_right hb2.2 (pow_nonneg h₀.le n)]

end
end Energy.Overlap

namespace Energy.Overlap
noncomputable section
open Real Filter Topology

theorem overlap_rates (hm : Mixing) (hp : PairMoment) {L R s : ℝ} (hL : 4/3 < L)
    (hR : 1 < R) (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * rate s < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ H : ℝ in atTop,
      slope * (log H / log L) - B ≤ overlapLimit H ∧
      overlapLimit H ≤ slope * (log H / log R) + B := by
  obtain ⟨B,hB,hb⟩ := lower_powers hm hp hL
  obtain ⟨C,hC,hc⟩ := upper_powers hm hp hR hs hu hr
  have hD := slope_pos hm hp
  have hL1 : 1 < L := by linarith
  have hL0 := zero_lt_one.trans hL1
  have hR0 := zero_lt_one.trans hR
  have hl := log_pos hL1
  have hr' := log_pos hR
  have hh : Tendsto (fun x : ℝ => ⌊log x / log L⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.atTop_div_const hl)
  refine ⟨B+C+slope,by positivity,?_⟩
  filter_upwards [hh.eventually hb,eventually_ge_atTop 1] with H hf hH
  have hH0 := zero_lt_one.trans_le hH
  have hn := log_nonneg hH
  let n := ⌊log H / log L⌋₊
  let k := ⌈log H / log R⌉₊
  have he : L^n ≤ H := by
    rw [← log_le_log_iff (by positivity) hH0,log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hn hl.le))
  have hg : H ≤ R^k := by
    rw [← log_le_log_iff hH0 (by positivity),log_pow]
    exact (div_le_iff₀ hr').mp (Nat.le_ceil _)
  constructor
  · apply le_trans _ (limit_mono he)
    have ht : log H / log L < n+1 := Nat.lt_floor_add_one _
    change slope*n - B ≤ overlapLimit (L^n) at hf
    linarith [mul_le_mul_of_nonneg_left ht.le hD.le]
  apply ((limit_mono hg).trans (hc k)).trans
  have ht : (k:ℝ) < log H / log R + 1 := Nat.ceil_lt_add_one (div_nonneg hn hr'.le)
  linarith [mul_le_mul_of_nonneg_left ht.le hD.le]

theorem deficit_rates (hm : Mixing) (hp : PairMoment) {L R s : ℝ} (hL : 4/3 < L)
    (hR : 1 < R) (hs : 1/2 ≤ s) (hu : s ≤ 1) (hr : R^s * rate s < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      log m / log L - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d ∧
      (m:ℝ) - (d+m:ℕ)*totalVariation m d ≤ log m / log R + B := by
  obtain ⟨B,hB,hb⟩ := overlap_rates hm hp hL hR hs hu hr
  obtain ⟨C,hC,hc⟩ := normalized_variation hm hp 0
  obtain ⟨M,hM,hL'⟩ := log_comparison hm hp
  have hd := slope_pos hm hp
  have hl := log_pos (show 1 < L by linarith)
  have hr' := log_pos hR
  have ht : Tendsto collision atTop atTop := by
    obtain ⟨A,hA,ha⟩ := scalar_uniform hm hp
    apply tendsto_atTop.2
    intro k
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((k+A)/slope))]
      with n hn
    linarith [(div_le_iff₀ hd).mp hn,abs_le.mp (ha n)]
  refine ⟨M/log L + M/log R + (B+C+|intercept|)/slope,by positivity,?_⟩
  filter_upwards [ht.eventually hb,hc,hL',eventually_ge_atTop 1] with m h1 h2 h3 h4 d
  have h := h2 d
  rw [pow_zero,mul_one,abs_le] at h
  have hn : (m:ℝ) ≤ (d+m:ℕ) := by exact_mod_cast Nat.le_add_left m d
  have hx : (0:ℝ) < m := by positivity
  have he : |intercept * (1 - (m:ℝ)/(d+m:ℕ))| ≤ |intercept| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ((div_le_one (hx.trans_le hn)).mpr hn))]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (by positivity))
  have ha := div_le_div_of_nonneg_right (show log m ≤ log (collision m)+M by
    linarith [abs_le.mp h3]) hl.le
  have hg := div_le_div_of_nonneg_right (show log (collision m) ≤ log m+M by
    linarith [abs_le.mp h3]) hr'.le
  rw [add_div] at ha hg
  have hf := div_mul_cancel₀ (B+C+|intercept|) hd.ne'
  constructor
  · apply le_of_mul_le_mul_right _ hd
    linarith only [h1.1,h.1,(abs_le.mp he).2,hf,mul_le_mul_of_nonneg_right ha hd.le,
      mul_nonneg hd.le (div_nonneg hM hr'.le)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [h1.2,h.2,(abs_le.mp he).1,hf,mul_le_mul_of_nonneg_right hg hd.le,
    mul_nonneg hd.le (div_nonneg hM hl.le)]

end
end Energy.Overlap
