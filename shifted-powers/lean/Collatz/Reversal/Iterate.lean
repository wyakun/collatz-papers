module

public import Collatz.Reversal.Error

/-!
# Contraction at every threshold, including atoms
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

variable {q : ℝ} {d : ℕ}

theorem iterate (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (N b z : ℕ) :
    ∀ᶠ t in atTop, ∀ u : ℝ, distanceSum q u d b z t ≤
      ε + 2*(1/(1-q))*eta q^N*price q u := by
  induction N generalizing b z with
  | zero =>
    have hh := (length_limit hq hl (target_fixed z) hd b).eventually (Iio_mem_nhds hε)
    filter_upwards [remains b,expected_sum hq hl hd,hh] with t ht he h u
    rw [pow_zero,mul_one]
    exact (start_error hq hl hd ht he u z).trans (add_le_add (le_of_lt h) le_rfl)
  | succ N ih =>
    filter_upwards [remains (b+1),remains (z+1),expected_sum hq hl hd,
      ih (b+1) z,ih (b+1) (z+1)] with t hb hz he h₁ h₂ u
    by_cases hu : 0 < u
    · refine (error_step hq hd hb hz he hu).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (h₁ _) hq.1.le)
        (mul_le_mul_of_nonneg_left (h₂ _) hq.compl.1.le)).trans_eq ?_)
      rw [pow_succ,← mul_assoc (2*_) (eta q^N) (eta q),
        mul_assoc (2*_*eta q^N) (eta q) (price q u),← price_step]
      ring
    rw [distance_closed hq (not_lt.mp hu)]
    have := (eta_bias hq hl).1
    have := hq.compl.1
    have := price_pos q u
    positivity

/-- No continuity assumption on the distribution at the chosen thresholds. -/
theorem uniform_error (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (b z : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ u, 0 ≤ u → distanceSum q u d b z t < ε := by
  have hh := eta_bias hq hl
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hh.1.le hh.2).const_mul (2*(1/(1-q)))
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (Iio_mem_nhds (half_pos he))).exists
  filter_upwards [iterate hq hl hd (half_pos he) N b z] with t h u hu
  have hs : price q u ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_pos.mpr hl).le) hu)
  have hp := hq.compl.1
  have hη := hh.1
  have h₁ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(1/(1-q))*eta q^N) hs
  linarith only [h u,h₁,hN]

theorem moving (hq : Bias q) (hl : q < slope) (hd : 0 < d) (b z : ℕ)
    {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) :
    Tendsto (fun t => distanceSum q (u t) d b z t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_error hq hl hd b z he] with t ht
  have hh : 0 ≤ distanceSum q (u t) d b z t := tsum_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hh]
  exact ht _ (hu t)

end

end Collatz.Reversal
