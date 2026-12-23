module

public import Collatz.Rates.SquareSeed

/-!
# Matching lower bounds in the square case

The same coefficient works in both estimates. The extra power of time
is paid only when we require every prefix to survive.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers Filter

variable {t p : ℕ}

lemma ready_eventually : ∀ᶠ t in Filter.atTop, Ready t := by
  have hv := varBit_pos slope_bias
  obtain ⟨N,hN⟩ := exists_nat_gt ((96/varBit slope)^2)
  filter_upwards [Filter.eventually_ge_atTop (N+24)] with t ht
  have hL := seed_length (show 24 ≤ t by omega)
  rw [zeros_two] at hL
  refine ⟨by omega, ?_⟩
  rw [← div_le_iff₀' hv]
  have htm : (N:ℝ) ≤ free 2 3 t := by exact_mod_cast (show N ≤ free 2 3 t by omega)
  nlinarith only [htm,rt_sq (free 2 3 t),rt_pos (free 2 3 t),hN]

noncomputable def sqLower := cost 2 slope * rho 2 slope^3 * Z slope^2 / 32

lemma sqLower_pos : 0 < sqLower := by
  have hc := cost_pos tilt_slope 2
  have hr := geometric_square.1
  have hz := tilt_slope.odds.1
  unfold sqLower
  positivity

private lemma lower_from_seed (ht : Ready t) {P : Bits t → Prop}
    (hP : ∀ u, P u → High u)
    (h : 1 ≤ 32 * (mass slope 2 3 t 2 P * rt t ^ p)) :
    scale slope t * sqLower ≤ probability 2 t P * rt t^p := by
  have ha := term_lower tilt_slope (seed_length ht.1) hP (show 2 ≤ t by have := ht.1; omega)
  have hb := part_lower (by decide : 0 < 2) (large_square ht.1) (seed_index ht.1) P
  have hs := scale_pos tilt_slope t
  calc
    _ ≤ scale slope t * sqLower * (32 * (mass slope 2 3 t 2 P * rt t ^ p)) :=
      le_mul_of_one_le_right (mul_pos hs sqLower_pos).le h
    _ = (scale slope t * cost 2 slope * rho 2 slope^3 * Z slope^2 *
        mass slope 2 3 t 2 P) * rt t^p := by unfold sqLower; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha.trans hb) (pow_pos (rt_pos t) _).le

theorem square_endpoint_lower (ht : Ready t) :
    scale slope t * sqLower ≤ endpoint 2 t * rt t := by
  have hp : 0 < t := lt_of_lt_of_le (by decide) ht.1
  rw [endpoint_as le_rfl hp]
  have h : 1 ≤ 32 * (mass slope 2 3 t 2 High * rt t^1) := by
    rw [pow_one]
    exact (seed_atom ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (seed_endpoint ht.1) (rt_pos t).le) (by norm_num))
  simpa only [pow_one] using lower_from_seed ht (fun _ hw => hw) h

theorem square_survival_lower (ht : Ready t) :
    scale slope t * sqLower ≤ survival 2 t * rt t^3 := by
  have hp : 0 < t := lt_of_lt_of_le (by decide) ht.1
  rw [survival_as le_rfl hp]
  apply lower_from_seed ht (fun _ hw => hw.high hp)
  have hf := seed_length ht.1
  have hl : (free 2 3 t:ℝ) ≤ rt t^2 := by
    rw [rt_sq]
    exact_mod_cast (by omega : free 2 3 t ≤ t+1)
  have h1 := (seed_survival ht.1).trans (mul_le_mul_of_nonneg_right hl
    (mass_nonneg tilt_slope _ _ _ _ _))
  exact (seed_atom ht).trans (by
    linarith only [mul_le_mul_of_nonneg_right h1 (rt_pos t).le])

end Collatz.Rates
