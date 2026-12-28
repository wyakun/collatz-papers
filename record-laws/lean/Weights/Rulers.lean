module

public import Weights.Envelope
public import Weights.Mass
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Interpolation at every binary radius and the iterated-logarithm gauge. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2
open scoped ENNReal

def blockOf (n : ℕ) := Nat.log 4 n
def bitLog (n : ℕ) := (n:ℝ) * log 2
def fluct (x : ℝ) := √(x * log (log x))

lemma inside {n : ℕ} (hn : 0 < n) :
    spanAt (blockOf n) ≤ n ∧ n ≤ spanAt (blockOf n + 1) :=
  ⟨Nat.pow_log_le_self _ hn.ne',(Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le⟩

lemma block_top : Tendsto blockOf atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (spanAt k)] with n hn
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 4) ((span_pos k).trans_le hn).ne').mpr hn

lemma bitLog_top : Tendsto bitLog atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const log2pos

lemma fluct_small {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, fluct x ≤ a*x := by
  have hh := (isLittleO_log_rpow_atTop (zero_lt_one : (0:ℝ)<1)).bound (sq_pos_of_pos ha)
  filter_upwards [hh,eventually_gt_atTop 1] with x h hx
  have h₀ := log_pos hx
  have hp : 0 < x := by linarith
  simp only [Real.norm_eq_abs,rpow_one,abs_of_pos hp,abs_of_pos h₀] at h
  apply sqrt_le_iff.mpr
  have hl := log_le_sub_one_of_pos h₀
  have hub : log (log x) ≤ a^2*x := by linarith
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left hub hp.le]⟩

lemma cap_fluct {k n : ℕ} (hk : 8 ≤ k) (hn : spanAt k ≤ n) :
    capAt k ≤ 16 * fluct (bitLog n) := by
  have h8 : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hu := unit_pos k
  have h₁ : unitAt k ^ 2 / 2 ≤ bitLog n := by
    rw [← span_sq,bitLog]
    nlinarith [Nat.cast_le (α := ℝ) |>.mpr hn,log_two_gt_d9]
  have hx : 0 < bitLog n := lt_of_lt_of_le (by positivity) h₁
  have h₂ : (k:ℝ)/2 ≤ log (bitLog n) := by
    apply le_trans _ (log_le_log (by positivity) h₁)
    rw [log_div (by positivity) (by norm_num),log_pow,unitAt,log_pow]
    push_cast
    nlinarith [log_two_gt_d9,log_two_lt_d9]
  have h₃ : log (k+1) / 2 ≤ log (log (bitLog n)) := by
    have he : ((k:ℝ)+1) ≤ log (bitLog n)^2 := by nlinarith
    have ht := log_le_log (by positivity) he
    rw [log_pow] at ht
    push_cast at ht
    linarith
  have hp := mul_le_mul h₁ h₃ (div_nonneg (log_nonneg (by simp)) (by norm_num)) hx.le
  unfold capAt fluct
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<16)]
  apply le_sqrt_of_sq_le
  rw [div_pow,mul_pow,mul_pow,rootLog_sq]
  linarith only [hp]

def fine (B : ℝ) (r : ℝ≥0∞) :=
  ENNReal.ofReal (r.toReal^theta * exp (B * fluct (log (1/r.toReal))))

lemma rad_log (n : ℕ) : log (1/rad n) = bitLog n := by
  rw [rad,inv_pow,one_div,inv_inv,log_pow,bitLog]

lemma cost_at (s : ℝ) (n : ℕ) : rad n ^ s = exp (-s*bitLog n) := by
  rw [Real.rpow_def_of_pos (rad_pos _),← rad_log,one_div,log_inv]
  congr 1; ring

lemma fine_at (B : ℝ) (n : ℕ) : fine B (sizeAt n) =
    ENNReal.ofReal (exp (-theta*bitLog n+B*fluct (bitLog n))) := by
  rw [fine,sizeAt,ENNReal.toReal_ofReal (rad_pos n).le,rad_log,cost_at,exp_add]

lemma fine_small {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    ∀ᶠ n in atTop, B * fluct (bitLog n) ≤ a*bitLog n := by
  filter_upwards [bitLog_top.eventually (fluct_small (div_pos ha hB))] with n hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hB,mul_comm (fluct _)] at hn
  exact hn

lemma power_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => ENNReal.ofReal (exp (-a*bitLog n))) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (price_pos a).le (price_lt ha)
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [price_pow,bitLog]
  ring_nf

lemma fine_zero {B : ℝ} (hb : 0 < B) :
    Tendsto (fun n => fine B (sizeAt n)) atTop (𝓝 0) := by
  have he := half_pos theta_pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (power_zero he)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [fine_small hb he] with n hn
  rw [fine_at]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end
end Collatz.Weights
