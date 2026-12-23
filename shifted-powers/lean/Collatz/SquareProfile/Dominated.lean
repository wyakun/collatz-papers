module

public import Collatz.SquareProfile.Bounds
public import Mathlib.Analysis.PSeries

/-!
# Summable majorants across all valuations and endpoint excesses
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

lemma geometric_poly {r : ℝ} (hr : Bias r) (p : ℕ) :
    Summable (fun n : ℕ => r^n * poly n ^ p) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2
  have hs₀ := summable_pow_mul_geometric_of_norm_lt_one (2*p) hn
  have hs := (summable_nat_add_iff 1).mpr hs₀
  apply (hs.mul_right r⁻¹).congr
  intro n
  dsimp [poly]
  rw [pow_succ,Nat.cast_add,Nat.cast_one,pow_mul]
  have := hr.1
  field_simp

lemma geometric_quadratic {r : ℝ} (hr : Bias r) :
    Summable (fun n : ℕ => r^n * poly n) := by
  simpa only [pow_one] using geometric_poly hr 1

lemma tail_sum : Summable tail := by
  have hp : Summable (fun h => 1 / poly h) := by
    simpa only [poly,Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply (geometric_poly geometric_square 2).mul_of_nonneg hp
  · exact fun n => mul_nonneg (pow_nonneg geometric_square.1.le _) (sq_nonneg _)
  · exact fun h => div_nonneg zero_le_one (poly_pos _).le

def envelope (z : ℕ × ℕ) :=
  (rho 2 slope ^ z.1 * poly z.1) * (Z slope ^ z.2 * poly z.2)

lemma envelope_nonneg (z : ℕ × ℕ) : 0 ≤ envelope z :=
  mul_nonneg (mul_nonneg (pow_nonneg geometric_square.1.le _) (poly_pos _).le)
    (mul_nonneg (pow_nonneg tilt_slope.odds.1.le _) (poly_pos _).le)

lemma envelope_sum : Summable envelope := by
  apply (geometric_quadratic geometric_square).mul_of_nonneg
    (geometric_quadratic tilt_slope.odds)
  · exact fun _ => mul_nonneg (pow_nonneg geometric_square.1.le _) (poly_pos _).le
  · exact fun _ => mul_nonneg (pow_nonneg tilt_slope.odds.1.le _) (poly_pos _).le

lemma factor_bound {y C : ℝ} (t : ℕ) (hy : 0 ≤ y) (hc : y ≤ C * poly k * poly h) :
    factor t k h * y ≤ cost 2 slope * C * envelope (k,h) := by
  have h₁ := cost_pos tilt_slope 2
  have h₂ := geometric_square.1
  have h₃ := tilt_slope.odds.1
  apply (mul_le_mul (factor_le t k h) hc hy (by positivity)).trans
  dsimp [envelope]
  exact le_of_eq (by ring)

lemma prediction_bound (c : Condition) :
    ∃ C : ℝ, 0 < C ∧ ∀ t z, prediction c t z ≤ C * envelope z := by
  obtain ⟨C,hC,h⟩ := profile_growth c
  exact ⟨_,mul_pos (cost_pos tilt_slope 2) hC,
    fun t z => factor_bound t (profile_nonneg c t z.1 z.2) (h t _ _)⟩

lemma prediction_sum (c : Condition) (t : ℕ) : Summable (prediction c t) := by
  obtain ⟨C,_,h⟩ := prediction_bound c
  exact Summable.of_nonneg_of_le (pred_nonneg _ _) (h t) (envelope_sum.mul_left C)

lemma retained_bound (c : Condition) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 24 ≤ t → ∀ k, k < stop 2 t → ∀ h,
      observed c t (k,h) ≤ C * envelope (k,h) := by
  have hv := varBit_pos slope_bias
  have hc : ∃ C : ℝ, 0 < C ∧ ∀ t, 24 ≤ t → LocalBound (t := t) (event c) C (power c) := by
    cases c with
    | high => exact ⟨1 / varBit slope,by positivity,fun t _ => local_endpoint t⟩
    | safe => exact ⟨288 / varBit slope^3,by positivity,fun _ ht => local_survival ht⟩
  obtain ⟨C,hC,hc⟩ := hc
  refine ⟨cost 2 slope * (27*C),mul_pos (cost_pos tilt_slope 2) (by positivity),?_⟩
  intro t ht k hk h
  have hm := mass_nonneg tilt_slope 2 k t h (event c)
  dsimp [observed,array]
  rw [tilted_joint _ _ ht hk,mul_comm, mul_assoc]
  exact factor_bound t (mul_nonneg hm (by positivity))
    ((mul_le_mul_of_nonneg_left (root_le c t) hm).trans
      (transfer_time ht (power_le c) (hc t ht) hk h))

def error (c : Condition) (t : ℕ) (z : ℕ × ℕ) := |observed c t z - prediction c t z|

lemma domination (c : Condition) :
    ∃ g : ℕ × ℕ → ℝ, Summable g ∧ ∀ t, 24 ≤ t → ∀ z, error c t z ≤ g z := by
  obtain ⟨A,hA,ha⟩ := retained_bound c
  obtain ⟨B,_,hb⟩ := prediction_bound c
  refine ⟨_,((envelope_sum.mul_left A).add (tail_sum.mul_left 256)).add
    (envelope_sum.mul_left B),?_⟩
  rintro t ht ⟨k,h⟩
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (obs_nonneg _ _ _),abs_of_nonneg (pred_nonneg _ _ _)]
  apply add_le_add _ (hb t _)
  by_cases hk : k < stop 2 t
  · exact (ha t ht k hk h).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (tail_nonneg _)))
  exact (omitted_bound c ht (not_lt.mp hk) h).trans (le_add_of_nonneg_left
    (mul_nonneg hA.le (envelope_nonneg _)))

end

end Collatz.SquareProfile
