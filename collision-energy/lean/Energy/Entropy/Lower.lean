module

public import Energy.Entropy.Loss

@[expose] public section

/-! For every exponent strictly above the relative entropy the
asymptotic comparison has a bounded additive error. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

open Overlap (limit_mono)

lemma powers (hm : Mixing) (hp : PairMoment) {θ r b : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hf : Regular θ) (hr : 0 < r) (hd : divergence θ < r) (hb : r < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      slope*(r/b)*n - B ≤ overlapLimit (exp r ^ n) := by
  have hD := slope_pos hm hp
  have hb0 := hr.trans hb
  obtain ⟨a,ha,har⟩ := exists_between (max_lt hr hd)
  let x := exp a
  have hx : 1 < x := one_lt_exp_iff.mpr ((le_max_left _ _).trans_lt ha)
  have hx' : divergence θ < log x := by
    rw [show log x = a from log_exp _]
    exact (le_max_right _ _).trans_lt ha
  have hx0 := zero_lt_one.trans hx
  let ε := slope-slope*(r/b)
  have he : 0 < ε := sub_pos.mpr (mul_lt_of_lt_one_right hD ((div_lt_one hb0).mpr hb))
  obtain ⟨C,hC,hc⟩ := accumulated hp hθ hf hx hx' he
  obtain ⟨B,hB,hb'⟩ := scalar_uniform hm hp
  have hr1 := one_lt_exp_iff.mpr hr
  have hr0 := exp_pos r
  have hxr : x < exp r := exp_lt_exp.mpr har
  have ht : Tendsto (fun n : ℕ => 1/(exp r)^n + n*(x/exp r)^n) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/exp r)
      ((div_lt_one hr0).mpr hr1)
    have hl := tendsto_pow_const_mul_const_pow_of_lt_one 1
      (div_nonneg hx0.le hr0.le) ((div_lt_one hr0).mpr hxr)
    simpa only [one_div_pow,pow_one,add_zero] using hh.add hl
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const zero_lt_one,hc] with n hn hn'
  have hl : 1+n*x^n ≤ exp r ^ n := by
    rw [div_pow,← mul_div_assoc,← add_div] at hn
    exact ((div_lt_one (pow_pos hr0 n)).mp hn).le
  apply le_trans _ ((overlap_le_limit _ n).trans (limit_mono hl))
  unfold ε at hn'
  linarith only [abs_le.mp (hb' n),hn']

theorem improved_overlap (hm : Mixing) (hp : PairMoment) {θ b : ℝ}
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hf : Regular θ) (hb : 0 < b) (hd : divergence θ < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ H : ℝ in atTop, slope*(log H/b) - B ≤ overlapLimit H := by
  obtain ⟨r,hr,hrb⟩ := exists_between (max_lt hb hd)
  have hr' := (le_max_left _ _).trans_lt hr
  obtain ⟨B,hB,h⟩ := powers hm hp hθ hf hr' ((le_max_right _ _).trans_lt hr) hrb
  have hD := slope_pos hm hp
  have hh : Tendsto (fun x : ℝ => ⌊log x / r⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_atTop.atTop_div_const hr')
  refine ⟨B+slope*(r/b),by positivity,?_⟩
  filter_upwards [hh.eventually h,eventually_ge_atTop 1] with H hf hH
  let n := ⌊log H / r⌋₊
  have he : exp r ^ n ≤ H := by
    rw [← log_le_log_iff (by positivity) (zero_lt_one.trans_le hH),log_pow,log_exp]
    exact (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg (log_nonneg hH) hr'.le))
  apply le_trans _ (hf.trans (limit_mono he))
  have ht : log H/r < n+1 := Nat.lt_floor_add_one _
  have hl := div_le_div_of_nonneg_right ((div_lt_iff₀ hr').mp ht).le hb.le
  rw [add_mul,one_mul,add_div,mul_div_assoc] at hl
  unfold n at hl
  linarith only [mul_le_mul_of_nonneg_left hl hD.le]

theorem improved_deficit (hm : Mixing) (hp : PairMoment) {θ b : ℝ}
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hf : Regular θ) (hb : 0 < b) (hd : divergence θ < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      log m / b - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d := by
  obtain ⟨B,hB,h⟩ := improved_overlap hm hp hθ hf hb hd
  obtain ⟨C,hC,hc⟩ := normalized_variation hm hp 0
  obtain ⟨M,hM,hL⟩ := log_comparison hm hp
  have hD := slope_pos hm hp
  have ht : Tendsto collision atTop atTop := by
    obtain ⟨A,hA,ha⟩ := scalar_uniform hm hp
    apply tendsto_atTop.2
    intro k
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((k+A)/slope))]
      with n hn
    linarith [(div_le_iff₀ hD).mp hn,abs_le.mp (ha n)]
  refine ⟨M/b+(B+C+|intercept|)/slope,by positivity,?_⟩
  filter_upwards [ht.eventually h,hc,hL,eventually_ge_atTop 1] with m h1 h2 h3 h4 d
  have ha := h2 d
  rw [pow_zero,mul_one,abs_le] at ha
  have hn : (m:ℝ) ≤ (d+m:ℕ) := by exact_mod_cast Nat.le_add_left m d
  have hx : (0:ℝ) < m := by positivity
  have he : |intercept * (1 - (m:ℝ)/(d+m:ℕ))| ≤ |intercept| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ((div_le_one (hx.trans_le hn)).mpr hn))]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (by positivity))
  have hg := div_le_div_of_nonneg_right (show log m ≤ log (collision m)+M by
    linarith [abs_le.mp h3]) hb.le
  rw [add_div] at hg
  have hi := div_mul_cancel₀ (B+C+|intercept|) hD.ne'
  apply le_of_mul_le_mul_right _ hD
  linarith only [h1,ha.1,(abs_le.mp he).2,hi,mul_le_mul_of_nonneg_right hg hD.le]

end
end Energy.Entropy
