module

public import Collatz.HigherProfile.Turn

/-!
# Rescaling the joint probability of the two discrete observables
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

def actual (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  rescale d t * raw d c t z

def working (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  rescale d t * kept d c t z

lemma actual_sum (d : ℕ) (c : Condition) (t : ℕ) : Summable (actual d c t) :=
  (raw_sum d c t).mul_left _

lemma working_sum (d : ℕ) (c : Condition) (t : ℕ) : Summable (working d c t) :=
  (kept_sum d c t).mul_left _

lemma actual_nn (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :
    0 ≤ actual d c t z := mul_nonneg (rescale_pos d t).le (raw_nn d c t z)

variable {d t : ℕ}

theorem actual_total (d : ℕ) (c : Condition) (ht : 0 < t) :
    total (actual d c t) = rescale d t * probability d t (event c) := by
  rw [← raw_total d c ht,total,total]
  simp only [actual,tsum_mul_left]

theorem cutoff_negligible (hd : 3 ≤ d) :
    Tendsto (fun t => rescale d t * (1/2^stop d t)) atTop (𝓝 0) := by
  have hg : Tendsto (fun t => t-bar t) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [remains b] with t h
    omega
  have hq := tilt_qd hd
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hq.bpos).le
    (inv_lt_one_of_one_lt₀ hq.base)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hh.comp hg) (Eventually.of_forall fun t => mul_nonneg (rescale_pos _ _).le
    (by positivity)) ?_
  filter_upwards [remains 0] with t ht
  exact power_reserve hd ht

theorem omitted_gap (hd : 3 ≤ d) (c : Condition) :
    Tendsto (fun t => gap (actual d c t) (working d c t)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cutoff_negligible hd) (Eventually.of_forall fun t => gap_nonneg _ _) ?_
  filter_upwards [remains 0,eventually_gt_atTop 0] with t hb ht
  simp only [gap,actual,working,← mul_sub,abs_mul,abs_of_pos (rescale_pos d t),tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (truncation (by omega) c ht hb) (rescale_pos d t).le

end

end Collatz.HigherProfile
