module

public import Collatz.HigherProfile.Totals

/-!
# Uniform positivity of the main term under both tests
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d t : ℕ}

def lower (d : ℕ) :=
  Z (qd d) * Z (qd d) * Reversal.psi (qd d) 1

lemma lower_pos (hd : 3 ≤ d) : 0 < lower d := by
  have hq := tilt_qd hd
  exact mul_pos (mul_pos hq.odds.1 hq.odds.1)
    (Reversal.psi_pos hq.bias (qd_lt_slope hd) zero_lt_one)

theorem right_min (hd : 3 ≤ d) (c : Condition) (t : ℕ) :
    lower d ≤ total (right d c t) := by
  have hq := tilt_qd hd
  apply le_trans _ ((sum_right hd c t).le_tsum 1 (fun k _ => (right_range hd c t k).1))
  have hh : Reversal.psi (qd d) 1 ≤ Reversal.restriction (qd d) c t 1 := by
    cases c with
    | high => exact (Reversal.psi_bounds hq.bias 1).2
    | safe =>
      apply Reversal.psi_mono hq.bias
      rw [finish_phase,Nat.cast_one]
      exact le_add_of_nonneg_right (finish_pos _ _).le
  rw [right,pow_one,lower]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (cyclic_bounds hq t).1 hq.odds.1.le)
    hh (Reversal.psi_bounds hq.bias 1).1
    (mul_nonneg hq.odds.1.le (hq.odds.1.le.trans (cyclic_bounds hq t).1))

lemma raw_pos (hd : 3 ≤ d) (ht : 0 < t) (c : Condition) : 0 < total (raw d c t) := by
  have hd' : 2 ≤ d := by omega
  have hh := probability_bounds hd' ht
  rw [raw_total d c ht]
  cases c with
  | high => rw [event,← endpoint_as hd' ht]; exact hh.1.trans_le hh.2.1
  | safe => rw [event,← survival_as hd' ht]; exact hh.1

lemma actual_pos (hd : 3 ≤ d) (ht : 0 < t) (c : Condition) : 0 < total (actual d c t) := by
  rw [actual_total d c ht,← raw_total d c ht]
  exact mul_pos (rescale_pos d t) (raw_pos hd ht c)

lemma grid_floor (hd : 3 ≤ d) :
    ∀ᶠ t in atTop, 1/2 ≤ total (massGrid (qd d) d t) :=
  ((grid_limit hd).eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).mono
    fun _ h => le_of_lt h

theorem model_floor (hd : 3 ≤ d) (c : Condition) :
    ∀ᶠ t in atTop, coeff d*(1/2)*lower d ≤ total (model d c t) := by
  filter_upwards [grid_active hd,grid_floor hd] with t ht hg
  rw [model_total hd c ht]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hg (coeff_pos hd).le) (right_min hd c t)
    (lower_pos hd).le (mul_nonneg (coeff_pos hd).le (by linarith))

end

end Collatz.HigherProfile
