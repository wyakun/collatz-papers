module

public import Records.BandMass

/-! The relative error in the band. The finite certificate uses log n for n large. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open Scale (x rateV)
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay
variable {n : ℕ} {C R : ℝ}

def err (n : ℕ) := x n ^ 5 / √(n:ℝ)

lemma err_nonneg (n : ℕ) : 0 ≤ err n := by
  have hx : 0 ≤ x n := by
    cases n with
    | zero => simp [x]
    | succ n => exact log_nonneg (by push_cast; simp)
  unfold err
  positivity

lemma err_small (hr : 0 < R) : ∀ᶠ n : ℕ in atTop, err n ≤ R := by
  filter_upwards [Scale.log_small (sq_pos_of_pos hr) 1 10,eventually_gt_atTop 0] with n h hn
  rw [err,div_le_iff₀ (by positivity)]
  have ht : (x n^5)^2 ≤ (R*√(n:ℝ))^2 := by
    rw [← pow_mul,mul_pow,Real.sq_sqrt (by positivity)]
    simpa using h
  nlinarith [show 0 ≤ R*√(n:ℝ) by positivity]

lemma relative_small (hc : 0 < C) (hr : 0 < R) :
    ∀ᶠ n : ℕ in atTop, C*err n ≤ R := by
  filter_upwards [err_small (div_pos hr hc)] with n h
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp h

lemma rate_bound (hn : 0 < n) :
    rateV n ≤ 8*db n*err n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ x n := log_nonneg hh
  have h₀ : (√(n:ℝ))^2 = n := Real.sq_sqrt (by positivity)
  have hr := rt_pos n
  have ht : rt n ≤ 2*√(n:ℝ) := by nlinarith [rt_sq n,Real.sqrt_nonneg (n:ℝ)]
  have he : rt n^3*√(n:ℝ) ≤ 8*(n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ht 3)
      (Real.sqrt_nonneg (n:ℝ))).trans
    rw [mul_pow,mul_assoc,← pow_succ,show 3+1=2*2 by decide,pow_mul,h₀]
    norm_num
  rw [rateV,err,Collatz.Bridge.decay]
  have := Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ x n^5 by positivity)]

lemma transfer_rate (hn : 0 < n) :
    Band.entropyScale n * rateV n ≤ 8 * Band.size n * err n := by
  apply (mul_le_mul_of_nonneg_left (rate_bound hn) (Band.entropy_pos n).le).trans
  exact le_of_eq (by unfold Band.size; ring)

lemma fee_rate (hn : 0 < n) (hx : 1 ≤ x n) : Scale.unit n ≤ 8*err n := by
  have hd : db n ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ (one_le_rt n))
    |>.trans (by norm_num)
  apply ((Scale.unit_le hn hx).trans (rate_bound hn)).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (err_nonneg n)

end Starts

end
end Collatz.B2
