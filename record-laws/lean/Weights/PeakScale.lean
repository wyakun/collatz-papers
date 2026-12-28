module

public import Weights.Reach
public import Weights.Scales

/-! The choice of exponential parameter on the kth geometric block. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2

def rootLog (k : ℕ) := √(log (k+1))
def capAt (k : ℕ) := 8*unitAt k*rootLog k
def probe (k : ℕ) := rootLog k/unitAt k

lemma log_top : Tendsto (fun k : ℕ => log (k+1)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma rootLog_sq (k : ℕ) : rootLog k ^ 2 = log (k+1) :=
  sq_sqrt (log_nonneg (by simp))

lemma rootLog_ge : ∀ᶠ k in atTop, 1 ≤ rootLog k := by
  filter_upwards [log_top.eventually (eventually_ge_atTop 1)] with k hk
  exact le_sqrt_of_sq_le (by rwa [one_pow])

lemma rootLog_nn (k : ℕ) : 0 ≤ rootLog k := sqrt_nonneg _

lemma rootLog_le (k : ℕ) : rootLog k ≤ (k:ℝ)+1 := by
  apply sqrt_le_iff.mpr
  have he := log_le_sub_one_of_pos (show (0:ℝ)<k+1 by positivity)
  exact ⟨by positivity,by nlinarith⟩

lemma probe_zero : Tendsto probe atTop (𝓝 0) := by
  have hu := (unit_sum 1).tendsto_atTop_zero.add (unit_sum 0).tendsto_atTop_zero
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro k; exact div_nonneg (rootLog_nn _) (unit_pos _).le
  intro k
  simp only [pow_one,pow_zero,← add_div]
  exact div_le_div_of_nonneg_right (rootLog_le _) (unit_pos _).le

lemma probe_cap (k : ℕ) : probe k*capAt k = 8*log (k+1) := by
  have hu := unit_pos k
  rw [← rootLog_sq,capAt,probe]
  field_simp

lemma probe_exp (k : ℕ) :
    exp (probe k^2*spanAt (k+1)-probe k*capAt k) = 1/((k:ℝ)+1)^4 := by
  have hu := unit_pos k
  have he : probe k ^ 2 * spanAt (k+1) = 4 * log (k+1) := by
    rw [span_sq,unit_succ,← rootLog_sq,probe]
    field_simp
    ring
  rw [he,probe_cap,show 4 * log (k+1)-8 * log (k+1) = -log (((k:ℝ)+1)^4) by
    rw [log_pow]; push_cast; ring,exp_neg,exp_log (by positivity),one_div]

lemma cap_large (A : ℝ) : ∀ᶠ k : ℕ in atTop, 5*(k:ℝ)+A ≤ capAt k := by
  filter_upwards [small_offset A,rootLog_ge] with k h hl
  have ht : tol k ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by simp))
  have hu := unit_pos k
  unfold lowerAt at h
  unfold capAt
  nlinarith

lemma reach_probe {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ k in atTop, prob Rates.slope (Crossing.reach R (capAt k) (n := spanAt (k+1))) ≤
      8*(R+1)*probe k*(1/((k:ℝ)+1)^4) := by
  have hc : Tendsto (fun k => probe k*(R+1)) atTop (𝓝 0) := by
    simpa using probe_zero.mul_const (R+1)
  filter_upwards [hc.eventually (gt_mem_nhds zero_lt_one),
    probe_zero.eventually (gt_mem_nhds zero_lt_one), log_top.eventually (eventually_ge_atTop 1)]
      with k hk ht hl
  have hb : 1 ≤ probe k*capAt k := by rw [probe_cap]; linarith
  rw [← probe_exp]
  exact Crossing.reach_prob (div_nonneg (rootLog_nn _) (unit_pos _).le) ht.le hb hR hk.le _

end
end Collatz.Weights
