module

public import Collatz.SquareProfile.Growth

/-!
# A single summable bound for omitted layers, including the exceptional input
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

def observed (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  Real.sqrt t ^ power c * (time t * array (t := t) (event c) z)

def prediction (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  factor t z.1 z.2 * profile c t z.1 z.2

lemma obs_nonneg (c : Condition) (t : ℕ) (z : ℕ × ℕ) : 0 ≤ observed c t z :=
  mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (joint_nonneg _ _ _))

lemma pred_nonneg (c : Condition) (t : ℕ) (z : ℕ × ℕ) : 0 ≤ prediction c t z :=
  mul_nonneg (factor_nonneg _ _ _) (profile_nonneg _ _ _ _)

lemma observed_sum (c : Condition) (t : ℕ) : Summable (observed c t) :=
  ((array_sum (t := t) (event c)).mul_left _).mul_left _

theorem cell_limit (c : Condition) (z : ℕ × ℕ) :
    Tendsto (fun t : ℕ => observed c t z - prediction c t z) atTop (𝓝 0) := by
  obtain ⟨k,h⟩ := z
  have hu (t : ℕ) : |factor t k h| ≤ cost 2 slope * rho 2 slope ^ k * Z slope ^ h := by
    rw [abs_of_nonneg (factor_nonneg _ _ _)]
    exact factor_le _ _ _
  apply (mul_bounded (scaled_profile c k h) (Eventually.of_forall hu)).congr'
  filter_upwards [retained k,eventually_ge_atTop 24] with t hk ht
  dsimp [observed,prediction,array]
  rw [tilted_joint _ _ ht hk]
  ring

lemma omitted_weight (ht : 24 ≤ t) (hk : stop 2 t ≤ k) :
    time t * (1/2^k) ≤ rho 2 slope ^ k := by
  have hb : bar t ≤ t := by have := large_square ht; omega
  have hc : bar t ≤ 2*k := (cutoff_iff (by decide : 0 < 2)).mp hk
  have hq := tilt_slope
  have he : 1/2^k ≤ scale slope t * rho 2 slope ^ k := by
    rw [rho_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (1:ℝ) = (B slope * Z slope * (2*slope))^bar t := by rw [tilt_cancel hq,one_pow]
      _ = B slope^bar t * Z slope^bar t * (2*slope)^bar t := by rw [mul_pow,mul_pow]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.base.le hb)
        (pow_pos hq.odds.1 _).le) (pow_le_pow_right₀ hq.twice.le hc)
        (pow_pos (zero_lt_one.trans hq.twice) _).le (scale_pos hq t).le
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ time t from (exp_pos _).le)).trans
  rw [← mul_assoc,phase_exact]
  exact mul_le_of_le_one_left (pow_nonneg geometric_square.1.le _) (phase_bounds t).2

lemma power_le (c : Condition) : power c ≤ 3 := by cases c <;> decide

lemma root_le (c : Condition) (t : ℕ) : Real.sqrt t ^ power c ≤ rt t ^ power c :=
  pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) _

def tail (z : ℕ × ℕ) := (rho 2 slope ^ z.1 * poly z.1 ^ 2) * (1 / poly z.2)

lemma tail_nonneg (z : ℕ × ℕ) : 0 ≤ tail z :=
  mul_nonneg (mul_nonneg (pow_nonneg geometric_square.1.le _) (sq_nonneg _))
    (div_nonneg zero_le_one (poly_pos _).le)

lemma omitted_bound (c : Condition) (ht : 24 ≤ t) (hk : stop 2 t ≤ k) (h : ℕ) :
    observed c t (k,h) ≤ 256 * tail (k,h) := by
  have hk₁ := poly_pos k
  have hr := geometric_square.1
  by_cases hh : t < h
  · simp only [observed,array,joint_zero (k := k) (h := h) _ (Or.inr hh),mul_zero]
    exact mul_nonneg (by norm_num) (tail_nonneg _)
  have hh₁ : poly h ≤ 16 * poly k := by
    have hc : bar t ≤ 2*k := (cutoff_iff (by decide : 0 < 2)).mp hk
    have hc' : (bar t:ℝ) ≤ 2*k := by exact_mod_cast hc
    have hh' : (h:ℝ) ≤ t := by exact_mod_cast (not_lt.mp hh)
    have he : (h:ℝ) + 1 ≤ 4*((k:ℝ)+1) := by
      nlinarith [bar_gt t,slope_bounds.1,Nat.cast_nonneg (α := ℝ) t]
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by unfold poly; ring)
  have ha : Real.sqrt t ^ power c ≤ 16 * poly k := by
    apply (root_le c t).trans ((square_tail_time t (power_le c)).trans _)
    unfold poly
    gcongr
  have hb : time t * joint (t := t) (event c) k h ≤ rho 2 slope ^ k :=
    (mul_le_mul_of_nonneg_left (joint_upper _ k h) (exp_pos _).le).trans (omitted_weight ht hk)
  apply (mul_le_mul ha hb (mul_nonneg (exp_pos _).le (joint_nonneg _ _ _))
    (by positivity)).trans
  dsimp [tail]
  rw [← mul_assoc,mul_one_div,le_div_iff₀ (poly_pos h)]
  exact (mul_le_mul_of_nonneg_left hh₁ (by positivity)).trans_eq (by ring)

end

end Collatz.SquareProfile
