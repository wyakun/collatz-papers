module

public import Weights.Frequency
public import Weights.Boundary
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Exact dimensions of the level and upper level sets at positive slopes.
For the upper bound we use all bit strings at a fixed time, without imposing
the extra bit needed for a completed gap. -/

@[expose] public section

namespace Collatz.Weights

open B2 Histories Rates MeasureTheory ProbabilityTheory
open Finset Filter Real
open scoped Topology ENNReal NNReal Classical

noncomputable section

variable {q s c : ℝ} {z : Ω} {n : ℕ}

def light (q s d : ℝ) (m : ℕ) :=
  univ.filter fun w : Bits m => price s ^ m ≤ exp (m*(-d))*wt q w

lemma light_sum (hq : Bias q) (s d : ℝ) (m : ℕ) :
    ∑ _w ∈ light q s d m, price s ^ m ≤ exp (m*(-d)) := by
  have hu : ∑ w : Bits m, wt q w = 1 := by simpa [prob,E] using prob_true (n := m) q
  have hv : ∑ w ∈ light q s d m, wt q w ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => (wt_pos hq w).le) hu.le
  refine le_trans (sum_le_sum fun _ hw => (mem_filter.mp hw).2) ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le hv

lemma light_at (hq : Bias q) (hi : Rates.slope < q) (hz : z ∈ remains 0)
    (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    (hu : binaryEntropy q*log 2 + 2*d ≤ s*log 2)
    (ha : rate q - d*log 2/((log q-log (1-q))*q) ≤ X z n/n) :
    takeBits (stamp z n) z ∈ light q s d (stamp z n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < q := hq.1
  have hl : 0 < log q - log (1-q) := by
    apply sub_pos.mpr
    exact log_lt_log hq.compl.1 (by linarith [slope_bounds.1])
  have he : (n:ℝ) ≤ stamp z n := by exact_mod_cast (stamp_range hz le_rfl hn).1
  have hc : count (takeBits (stamp z n) z) = n := (stamp_hit hz le_rfl hn).1.1
  have hs : -d*stamp z n ≤ (log q-log (1-q)) * (n-q*stamp z n) := by
    have h : -d*(n:ℝ) ≤ (log q-log (1-q)) * (n-q*stamp z n) := by
      apply le_of_mul_le_mul_right _ log2pos
      rw [rate,X] at ha
      field_simp at ha
      linarith only [ha]
    exact le_trans (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hd.le)) h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [price_pow, ← log_le_log_iff (exp_pos _) (mul_pos (exp_pos _) (wt_pos hq _)),
      log_exp, log_mul (exp_pos _).ne' (wt_pos hq _).ne', log_exp, log_wt hq, hc]
  linarith only [hs,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (stamp z n) : (0:ℝ) ≤ _)]

lemma upper_often (hz : z ∈ remains 0) {a b : ℝ}
    (h : a ≤ limsup (fun n : ℕ => X z n / n) atTop) (hb : b < a) :
    ∃ᶠ n : ℕ in atTop, b ≤ X z n / n := by
  have hu : ∀ᶠ n : ℕ in atTop, log 3 - 3*log 2 ≤ X z n / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht : (stamp z n:ℝ) ≤ 3 * n := by exact_mod_cast (stamp_range hz le_rfl hn).2.le
    rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n), X]
    linarith only [mul_le_mul_of_nonneg_right ht log2pos.le]
  exact (frequently_lt_of_lt_limsup
    (isBoundedUnder_of_eventually_ge hu).isCoboundedUnder_le (hb.trans_le h)).mono
      (fun _ hh => hh.le)

theorem rate_null (hq : Bias q) (hi : Rates.slope < q) (ht : binaryEntropy q < s) :
    Measure.hausdorffMeasure s (rateUpper (rate q)) = 0 := by
  let d := (s-binaryEntropy q)*log 2/2
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr ht) log2pos) (by norm_num)
  have hu : binaryEntropy q*log 2+2*d ≤ s*log 2 := by unfold d; linarith
  have hs := (entropy_pos hq).trans ht
  apply null_patches (α := Bits) (fun r => r^s) (fun m => exp (m*(-d)))
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd))
    (light q s d) (fun n _ => n) (fun _ w => w)
  · exact Eventually.of_forall fun _ _ _ => le_rfl
  · filter_upwards with n
    simp only [power_cost hs.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => price_nn _ _)]
    exact ENNReal.ofReal_le_ofReal (light_sum hq _ _ _)
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩ m
  have hp := hq.1
  have hl : 0 < log q - log (1-q) :=
    sub_pos.mpr (log_lt_log hq.compl.1 (by linarith [slope_bounds.1]))
  have hb : rate q - d*log 2/((log q-log (1-q))*q) < rate q :=
    sub_lt_self _ (div_pos (mul_pos hd log2pos) (mul_pos hl hp))
  obtain ⟨n,hn,ht'⟩ := frequently_atTop.mp (upper_often hz h hb) (m+1)
  have hn' : 0 < n := by omega
  exact ⟨_,(Nat.le_of_succ_le hn).trans (stamp_range hz le_rfl hn').1,_,
    light_at hq hi hz hn' hd hu ht',z,rfl,rfl⟩

theorem rate_dim_upper (hq : Bias q) (hi : Rates.slope < q) :
    dimH (rateUpper (rate q)) ≤ ENNReal.ofReal (binaryEntropy q) := by
  by_contra! h
  obtain ⟨r,hr,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  rw [ENNReal.ofReal_lt_iff_lt_toReal (entropy_pos hq).le ENNReal.coe_ne_top,
    ENNReal.coe_toReal] at hr
  exact ht.not_ge (dimH_le_of_hausdorffMeasure_ne_top (d := r)
    ((rate_null hq hi hr).trans_ne ENNReal.zero_ne_top))

lemma rate_sandwich (a : ℝ) (hc : 0 ≤ c) :
    rateLevel a c ⊆ rateLevel a 0 ∧ rateLevel a 0 ⊆ rateUpper a := by
  constructor
  · rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    exact ⟨z,⟨remains_zero hz hc,h⟩,rfl⟩
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  exact ⟨z,⟨hz,h.limsup_eq.ge⟩,rfl⟩

lemma rate_bounds {a c t : ℝ} (hc : 0 < c)
    (hl : ENNReal.ofReal t ≤ dimH (rateLevel a c))
    (hu : dimH (rateUpper a) ≤ ENNReal.ofReal t) :
    dimH (rateLevel a c) = ENNReal.ofReal t ∧
    dimH (rateLevel a 0) = ENNReal.ofReal t ∧
    dimH (rateUpper a) = ENNReal.ofReal t := by
  obtain ⟨h₁,h₂⟩ := rate_sandwich a hc.le
  have he := dimH_mono h₁
  have hf := dimH_mono h₂
  exact ⟨le_antisymm (he.trans (hf.trans hu)) hl,le_antisymm (hf.trans hu) (hl.trans he),
    le_antisymm hu (hl.trans (he.trans hf))⟩

theorem positive_spectrum (hq : Bias q) (hi : Rates.slope < q) :
    ∃ c : ℝ, 0 < c ∧
      dimH (rateLevel (rate q) c) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateLevel (rate q) 0) = ENNReal.ofReal (binaryEntropy q) ∧
      dimH (rateUpper (rate q)) = ENNReal.ofReal (binaryEntropy q) := by
  obtain ⟨u,hu,h⟩ := positive_survival hq hi
  have hp := (div_pos_iff_of_pos_right hq.1).mp h
  exact ⟨u,hu,rate_bounds hu (rate_level_lower hq hu.le hp) (rate_dim_upper hq hi)⟩

lemma rising.sublinear (h : rising z) :
    Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 0) := by
  obtain ⟨e,he,hh⟩ := h
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hh] with n hn
    exact div_nonneg hn.1.le (by positivity)
  filter_upwards [hh,he.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop 1] with n hn hu hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  rw [hn.2,← rpow_sub_one (by linarith : (n:ℝ) ≠ 0)]
  apply rpow_le_rpow_of_exponent_le hn'
  linarith only [hu]

theorem spectrum_start :
    ∃ c : ℝ, 0 < c ∧ dimH (rateLevel 0 c) = ENNReal.ofReal theta ∧
      dimH (rateLevel 0 0) = ENNReal.ofReal theta ∧
      dimH (rateUpper 0) = ENNReal.ofReal theta := by
  obtain ⟨u,hu,h,_⟩ := positive_dimension
  have hl : risingSet u ⊆ rateLevel 0 u := by
    rintro _ ⟨z,⟨hz,hr⟩,rfl⟩
    exact ⟨z,⟨hz,hr.sublinear⟩,rfl⟩
  have ht : upperGain = rateUpper 0 := upperGain_eq
  exact ⟨u,hu,rate_bounds hu (h.trans (dimH_mono hl))
    (by rw [← ht,upperGain_dimension])⟩

lemma rate_slope : rate Rates.slope = 0 := by
  rw [rate,sub_eq_zero,eq_div_iff slope_bias.1.ne',mul_comm,slope_log]

lemma entropy_slope : binaryEntropy Rates.slope = theta := rfl

lemma entropy_continuous : Continuous binaryEntropy := by
  have h := Real.continuous_mul_log
  exact (h.add (h.comp (continuous_const.sub continuous_id))).neg.div_const _

theorem maximal_dim : dimH (rateUpper (rate 1)) = 0 := by
  have ht : Tendsto (fun q => ENNReal.ofReal (binaryEntropy q)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.comp entropy_continuous).continuousWithinAt
      (x := 1) (s := Set.Iio 1)
    rw [ContinuousWithinAt, Function.comp_apply,
      show binaryEntropy 1 = 0 by simp [binaryEntropy], ENNReal.ofReal_zero] at h
    exact h
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds slope_bias.2)] with q hq hi
  have hu : q < 1 := hq
  have hv : Bias q := ⟨slope_bias.1.trans hi,hu⟩
  apply le_trans _ (rate_dim_upper hv hi)
  apply dimH_mono
  rintro _ ⟨z,⟨hz,h⟩,rfl⟩
  exact ⟨z,⟨hz,le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_left log2pos.le hv.1 hu.le) _) h⟩,rfl⟩

end
end Collatz.Weights
