module

public import Collatz.HigherProfile.Cut

/-!
# Exponential saving from the unused suffix length
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

/-- Normalizing factor for a fixed degree. -/
def rescale (d t : ℕ) := exp (t*rate d)

def cyclic (q : ℝ) (t : ℕ) := (Z q)^phase t

variable {d t : ℕ} {q : ℝ}

lemma rescale_pos (d t : ℕ) : 0 < rescale d t := exp_pos _

theorem exact_scale (hq : Tilt q) (hr : J q = rate d) (t : ℕ) :
    rescale d t * scale q t = cyclic q t := by
  have hz := hq.odds.1
  have hb := hq.bpos
  rw [cyclic,Real.rpow_def_of_pos hz,rescale,← hr,J,scale,phase,finish,add_zero]
  rw [show B q ^ t = exp ((t:ℝ)*log (B q)) by rw [exp_nat_mul,exp_log hb],
      show Z q ^ bar t = exp ((bar t:ℝ)*log (Z q)) by rw [exp_nat_mul,exp_log hz],
      ← exp_add,← exp_add]
  congr 1
  ring

theorem cyclic_bounds (hq : Tilt q) (t : ℕ) :
    Z q ≤ cyclic q t ∧ cyclic q t ≤ 1 := by
  have hz := hq.odds
  refine ⟨?_,Real.rpow_le_one hz.1.le hz.2.le (finish_pos t 0).le⟩
  simpa only [cyclic,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (phase_lt t)

theorem reserve (hq : Tilt q) (hd : 0 < d) (ht : bar t ≤ t) :
    B q^(t-bar t) * (1/2^stop d t) ≤ scale q t * rho d q ^ stop d t := by
  have hk : bar t ≤ d*stop d t := (cutoff_iff hd).mp le_rfl
  rw [rho_pow,← mul_div_assoc,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb := hq.bpos
  have hz := hq.odds.1
  calc
    _ = B q^(t-bar t) * (B q * Z q * (2*q))^bar t := by rw [tilt_cancel hq,one_pow,mul_one]
    _ = B q^t * Z q^bar t * (2*q)^bar t := by
      rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.twice.le hk)
      (scale_pos hq t).le

theorem power_reserve (hd : 3 ≤ d) (ht : bar t ≤ t) :
    rescale d t * (1/2^stop d t) ≤ (B (qd d))⁻¹^(t-bar t) := by
  have hq := tilt_qd hd
  have hh := reserve hq (show 0 < d by omega) ht
  rw [flat_higher hd,one_pow,mul_one] at hh
  have hr := (cyclic_bounds hq t).2
  rw [← exact_scale hq (J_higher hd)] at hr
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos hq.bpos _)]
  exact le_trans (le_of_eq (by ring :
    rescale d t * (1/2^stop d t) * B (qd d)^(t-bar t) =
      rescale d t * (B (qd d)^(t-bar t)*(1/2^stop d t))))
    ((mul_le_mul_of_nonneg_left hh (rescale_pos d t).le).trans hr)

end

end Collatz.HigherProfile
