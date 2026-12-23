module

public import Collatz.Fluctuations.Tail

/-!
# The square-root logarithmic window
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open Classical

variable {q : ℝ} {d : ℕ} {z : ℕ → ℕ}

theorem expected_tail (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => ∑' k, if outside q d r t k then expected q d t k else 0)
      atTop (𝓝 0) := by
  have ht := (grid_tail hq hl hd hr).const_mul (1/((d:ℝ)*(1-q)))
  rw [mul_zero] at ht
  simpa only [expected,← tsum_mul_left,mul_ite,mul_zero] using ht

lemma target_sum (q : ℝ) (d b : ℕ) (z : ℕ → ℕ) (t : ℕ) :
    Summable (keptMass q d b z t) := by
  apply summable_of_ne_finset_zero (s := range (stop d t))
  intro k hk
  simp [keptMass,mt mem_range.mpr hk]

theorem lengths_tail (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (hz : Target z) (b : ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => ∑' k, if outside q d r t k then keptMass q d b z t k else 0)
      atTop (𝓝 0) := by
  apply tail_transfer (Eventually.of_forall (target_sum q d b z))
    _ _ _ (length_limit hq hl hz hd b) _ (expected_tail hq hl hd hr)
  · filter_upwards [grid_sum hq hl hd] with t h
    exact h.mul_left _
  · filter_upwards with t k
    unfold keptMass
    split <;> [exact hit_nonneg hq _ _;exact le_rfl]
  filter_upwards with t k
  exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg d) hq.compl.1.le))
    (grid_nn hq d t k)

theorem log_window (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (hz : Target z) (b : ℕ) :
    Tendsto (fun t : ℕ => ∑' k : ℕ, if √(t:ℝ)*log t < |(d:ℝ)*k-center q*t|
      then keptMass q d b z t k else 0) atTop (𝓝 0) := by
  have hr := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    |>.atTop_div_const (spread_pos hq)
  refine (lengths_tail hq hl hd hz b hr).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply tsum_congr
  intro k
  have hs := spread_pos hq
  have h₀ : 0 < (t:ℝ) := by positivity
  have he : outside q d (fun i => log i/spread q) t k ↔
      √(t:ℝ)*log t < |(d:ℝ)*k-center q*t| := by
    rw [outside,standard hd,node,Nat.cast_mul,abs_div,abs_of_pos (by positivity :
      0 < spread q*√t),div_lt_div_iff₀ hs (by positivity)]
    rw [show log t*(spread q*√t) = (√t*log t)*spread q by ring,
      mul_lt_mul_iff_left₀ hs]
  simp only [he,Function.comp_def]

end

end Collatz.Fluctuations
