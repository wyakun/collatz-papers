module

public import Collatz.Rates.SquareLayers

/-!
# Summing the square bounds

The same summation applies to endpoint and survival probabilities,
with one and three powers of the square-root scale respectively.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {t k p : ℕ} {C : ℝ} {P : Bits t → Prop}

noncomputable def sqFactor (C : ℝ) :=
  cost 2 slope * geom (Z slope) * (27*C)

lemma sqFactor_pos (hc : 0 < C) : 0 < sqFactor C :=
  mul_pos (mul_pos (cost_pos tilt_slope _) (geom_pos tilt_slope.odds))
    (mul_pos (by norm_num) hc)

noncomputable def sqUpper (C : ℝ) := (sqFactor C + 16) * geom (rho 2 slope)

lemma sqUpper_pos (hc : 0 < C) : 0 < sqUpper C :=
  mul_pos (add_pos (sqFactor_pos hc) (by norm_num)) (geom_pos geometric_square)

lemma sq_part (ht : 24 ≤ t) (hp : p ≤ 3) (hc : 0 < C)
    (hH : ∀ u, P u → High u) (hP : LocalBound P C p) (hk : k < stop 2 t) :
    part 2 k t P * rt t^p ≤
      scale slope t * sqFactor C * (rho 2 slope^k * poly k) := by
  have hq := tilt_slope
  have h1 := scale_pos hq t
  have h2 := cost_pos hq 2
  have h3 := geometric_square.1
  have h4 := hq.odds.1
  have h5 := poly_pos k
  let A := scale slope t * cost 2 slope * (27*C) * (rho 2 slope^k * poly k)
  have ha : 0 ≤ A := by unfold A; positivity
  rw [measure_change hq (fitted (by decide : 0 < 2) (large_square ht) hk).1 hH,sum_mul]
  calc
    _ ≤ ∑ h ∈ range (t+1), A * (Z slope^h * poly h) := by
      apply sum_le_sum
      intro h _
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (transfer_time ht hp hP hk h)
        (by positivity : 0 ≤ scale slope t * cost 2 slope * rho 2 slope^k * Z slope^h)).trans ?_
      exact le_of_eq (by unfold A; ring)
    _ = A * ∑ h ∈ range (t+1), Z slope^h * poly h := (mul_sum _ _ _).symm
    _ ≤ A * geom (Z slope) := mul_le_mul_of_nonneg_left (geom_bound hq.odds _) ha
    _ = _ := by unfold A sqFactor; ring

lemma sq_rest (ht : 24 ≤ t) (hp : p ≤ 3) :
    1/2^stop 2 t * rt t^p ≤ scale slope t * 16 * geom (rho 2 slope) := by
  have hb : bar t ≤ t := le_trans (Nat.le_add_right _ _) (large_square ht)
  have hs := scale_pos tilt_slope t
  have hr := geometric_square.1
  have ha := rt_pos t
  calc
    _ ≤ scale slope t * rho 2 slope ^ stop 2 t * (16 * poly (stop 2 t)) :=
      mul_le_mul (omitted_scale tilt_slope (by decide : 0 < 2) hb) (square_tail_time t hp)
        (by positivity) (by positivity)
    _ = scale slope t * 16 * (rho 2 slope ^ stop 2 t * poly (stop 2 t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_term geometric_square _) (by positivity)

theorem sq_upper (ht : 24 ≤ t) (hp : p ≤ 3) (hc : 0 < C)
    (hH : ∀ u, P u → High u) (hP : LocalBound P C p) :
    probability 2 t P * rt t^p ≤ scale slope t * sqUpper C := by
  have hs := scale_pos tilt_slope t
  have ha := rt_pos t
  have hb : bar t ≤ t := le_trans (Nat.le_add_right _ _) (large_square ht)
  have hc' := sqFactor_pos hc
  have hcut := (truncated (by decide : 0 < 2) (stop_le (by decide) hb) P).2
  refine (mul_le_mul_of_nonneg_right hcut (pow_pos ha p).le).trans ?_
  rw [add_mul,sum_mul]
  have hsum : (∑ k ∈ range (stop 2 t), part 2 k t P * rt t^p) ≤
      scale slope t * sqFactor C * geom (rho 2 slope) := by
    exact (sum_le_sum fun k hk => sq_part ht hp hc hH hP (mem_range.mp hk)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geom_bound geometric_square _) (by positivity))
  exact (add_le_add hsum (sq_rest ht hp)).trans_eq (by unfold sqUpper; ring)

theorem square_endpoint_upper (ht : 24 ≤ t) :
    endpoint 2 t * rt t ≤ scale slope t * sqUpper (1 / varBit slope) := by
  have hv := varBit_pos slope_bias
  rw [endpoint_as le_rfl (by omega)]
  simpa only [pow_one] using sq_upper ht (by decide : 1 ≤ 3)
    (by positivity) (fun _ h => h) (local_endpoint t)

theorem square_survival_upper (ht : 24 ≤ t) :
    survival 2 t * rt t^3 ≤ scale slope t * sqUpper (288 / varBit slope^3) := by
  have hv := varBit_pos slope_bias
  rw [survival_as le_rfl (by omega)]
  exact sq_upper ht le_rfl (by positivity) (fun _ h => Safe.high h (by omega))
    (local_survival ht)

end Collatz.Rates
