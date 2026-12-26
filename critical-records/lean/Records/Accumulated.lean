module

public import Records.WholeTable

/-! The logarithmic sum along a path and its maximum at an odd endpoint. This connects the intercept criterion to the multiplicative excess of an actual orbit. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

variable {g z : ℝ}

def accumulated (X n : ℕ) :=
  ∑ i ∈ range n, log (1+1/(3*(U^[i] X:ℝ)))

theorem along (h : Path X Y n g z) :
    accumulated X n = log ((Y:ℝ)/(g*X)) := by
  induction h with
  | nil =>
    rename_i hx
    have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    simp [accumulated,hx'.ne']
  | @snoc Z Y k a g m h hy _ he ih =>
    have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := h.start_odd; omega)
    have hz' : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by have := h.end_odd; omega)
    have hp := h.gain_pos
    have he' : (2:ℝ)^a*Y=3*Z+1 := by exact_mod_cast he
    rw [accumulated,sum_range_succ,← accumulated,ih,(path_identify h).1,
      ← log_mul (by positivity) (by positivity)]
    congr 1
    rw [scale]
    field_simp
    linarith only [he']

theorem accumulated_eq (h : Path X Y n g z) :
    accumulated X n = log ((Y:ℝ)/(Y-z)) := by
  rw [along h,show (Y:ℝ)-z=g*X by linarith only [h.affine]]

theorem best (hy : Y%2=1) (n : ℕ) :
    IsGreatest {e : ℝ | ∃ X k, k ≤ n ∧ X%2=1 ∧ U^[k] X = Y ∧ accumulated X k = e}
      (log ((Y:ℝ)/(Y-table n Y))) := by
  obtain ⟨X,k,g,hk,hp⟩ := table_attains hy n
  refine ⟨⟨X,k,hk,hp.start_odd,(path_identify hp).1,accumulated_eq hp⟩,?_⟩
  rintro _ ⟨x,j,hj,hx,rfl,rfl⟩
  have h := path_actual hx j
  have hu := h.le_table hj
  have ht := table_strict hy n
  have hz : (0:ℝ) < U^[j] x := by exact_mod_cast (show 0 < U^[j] x by omega)
  rw [accumulated_eq h]
  exact log_le_log (div_pos hz (sub_pos.mpr (hu.trans_lt ht)))
    (div_le_div_of_nonneg_left hz.le (sub_pos.mpr ht) (by linarith))

lemma strict_entropy (x : ℝ) (hx : 0 < x) (he : x ≠ 1/2) :
    x*log x+x*log 2 > x-1/2 := by
  have hn : (2*x)⁻¹ ≠ 1 := inv_ne_one.mpr (by intro h; exact he (by linarith))
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity) hn) hx
  rw [log_inv,log_mul (by norm_num) hx.ne',mul_sub,
    show x*(2*x)⁻¹=1/2 by field_simp] at h
  linarith

theorem theta_lt : theta < 1 := by
  have hs : 1/2 < Rates.slope := by linarith [slope_bounds.1]
  rw [theta,div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [strict_entropy _ slope_bias.1 hs.ne',
    strict_entropy _ slope_bias.compl.1 (by linarith only [hs])]

theorem lambda_lt : lambda < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<3) (sub_neg.mpr theta_lt)

theorem densityScale_eq (n : ℕ) :
    Band.densityScale n = lambda^n * Collatz.Bridge.decay n := by
  rw [Band.densityScale,Band.size,Band.entropyScale,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),lambda,
    Real.rpow_sub (by norm_num : (0:ℝ)<3),Real.rpow_one,div_pow]
  ring

end Energy

end
end Collatz.B2
