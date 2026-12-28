module

public import Weights.Rising

/-! Gauge costs on the positive-gain family and the growth of each of its paths. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory Measure
open scoped ENNReal
variable {z : Ω} {a b c d : ℝ}

def smaller (a b : ℝ) (r : ℝ≥0∞) :=
  ENNReal.ofReal (r.toReal^theta * exp (a * log (1/r.toReal)^b))

lemma smaller_at (a b : ℝ) (n : ℕ) : smaller a b (sizeAt n) =
    ENNReal.ofReal (price theta ^ n * exp (a * bitLog n ^ b)) := by
  rw [smaller,sizeAt,ENNReal.toReal_ofReal (rad_pos n).le,rad_log,cost_at,price_pow,bitLog]
  ring_nf

lemma rising.dominates (hz : rising z) (a : ℝ) (hb : b < 1/2) :
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^b ≤ X z n := by
  obtain ⟨e,he,h⟩ := hz
  let t := (1/2-b)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : b+t-1/2 < 0 := by unfold t; linarith
  have ha := ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a)
  filter_upwards [h,he.eventually (le_mem_nhds ht'),ha,eventually_ge_atTop 1] with n hn hu hv hm
  have hm' : 1 ≤ (n:ℝ) := by exact_mod_cast hm
  have hu' : b+t-1/2 ≤ e n := hu
  have hv' : a ≤ (n:ℝ)^t := hv
  rw [hn.2,mul_comm]
  apply (mul_le_mul_of_nonneg_left hv' (rpow_nonneg (Nat.cast_nonneg n) _)).trans
  rw [← rpow_add (by linarith : 0 < (n:ℝ))]
  exact rpow_le_rpow_of_exponent_le hm' (by linarith)

lemma rising.tends (h : rising z) : Tendsto (X z) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  simpa only [rpow_zero,mul_one] using h.dominates a (by norm_num : (0:ℝ) < 1/2)

lemma rising.pays (h : rising z) (hz : z ∈ remains c) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht : b < 1/2) (hd : 0 < d) :
    ∀ᶠ n in atTop, a*bitLog (stamp z n+1)^b ≤ d*X z n := by
  filter_upwards [h.dominates (a*3^b/d) ht,eventually_gt_atTop 0] with n he hn
  have hu : bitLog (stamp z n+1) ≤ 3*(n:ℝ) := by
    have hv : stamp z n+1 ≤ 3*n := (stamp_range hz hc hn).2
    apply le_trans _ (show ((stamp z n+1:ℕ):ℝ) ≤ 3*n by exact_mod_cast hv)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_lt_d9])
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (bitLog_nn _) hu hb) ha).trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _),← mul_assoc]
  rw [div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm (X z n)] at he
  exact he

theorem rising_small (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : b < 1/2) :
    mkMetric (smaller a b) (risingSet c) = 0 := by
  obtain ⟨s,hs,h⟩ := mild_tilt
  apply cheap_null h (smaller a b)
  rintro _ ⟨z,⟨hz,hr⟩,rfl⟩
  have hz' : z ∈ remains 0 :=
    Set.mem_iInter.mpr fun i => run_mono (Nat.succ_pos _) le_rfl hc (Set.mem_iInter.mp hz i)
  refine ⟨z,rfl,hz',((hr.pays hz hc ha hb ht (sub_pos.mpr hs)).mono ?_).frequently⟩
  intro n hn
  rw [smaller_at]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_of_le_one (price_pos _).le
    (price_lt theta_pos).le (Nat.le_succ _)) (exp_monotone hn) (exp_pos _).le (price_nn _ _))

end
end Collatz.Weights
