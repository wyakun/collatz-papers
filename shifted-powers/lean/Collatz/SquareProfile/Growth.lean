module

public import Collatz.SquareProfile.Limit

/-!
# Polynomial control of both renewal factors and rescaling to the observation time
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

open Condition

lemma launch_pos (k : ℕ) : 0 < launch 2 k ↔ 3 ≤ k := by
  rw [launch,zeros_two]
  push_cast
  constructor
  · intro ha
    by_contra! hk
    have hv : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    nlinarith [slope_bounds.1,Nat.cast_nonneg (α := ℝ) k]
  intro hk
  have hv : (3:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [slope_bounds.2]

lemma finish_phase (t h : ℕ) : finish t h = h + phase t := by
  unfold phase finish
  push_cast
  ring

lemma renewal_growth {D : Line} (hd : D.Regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), x ≤ 2*n+1 → D.U x ≤ C * poly n := by
  obtain ⟨C,hC⟩ := renewal_bounds hd
  refine ⟨4*(|C|+1),by positivity,?_⟩
  intro n x hx
  by_cases h : 0 < x
  · apply (hC x h).2.trans
    calc
      _ ≤ (|C|+1) * (2*((n:ℝ)+1))^2 := by
        apply mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
      _ = _ := by unfold poly; ring
  rw [U_zero _ (not_lt.mp h)]
  exact mul_nonneg (by positivity) (poly_pos _).le

lemma profile_nonneg (c : Condition) (t k h : ℕ) : 0 ≤ profile c t k h := by
  cases c with
  | high => exact (density_pos slope_bias).le
  | safe =>
    exact mul_nonneg
      (mul_nonneg (density_pos slope_bias).le (U_nonneg regular_standard.flip _))
      (U_nonneg regular_standard _)

lemma profile_growth (c : Condition) :
    ∃ C : ℝ, 0 < C ∧ ∀ t k h, profile c t k h ≤ C * poly k * poly h := by
  have hd := density_pos slope_bias
  cases c with
  | high =>
    refine ⟨_,hd,fun _ k h => ?_⟩
    exact (le_mul_of_one_le_right hd.le (poly_one k)).trans
      (le_mul_of_one_le_right (mul_nonneg hd.le (poly_pos _).le) (poly_one h))
  | safe =>
    obtain ⟨A,hA,ha⟩ := renewal_growth regular_standard.flip
    obtain ⟨B,hB,hb⟩ := renewal_growth regular_standard
    refine ⟨density slope * A * B,by positivity,fun t k h => ?_⟩
    have hu : launch 2 k ≤ 2*k+1 := (launch_le 2 k).trans (by push_cast; linarith)
    have hv : finish t h ≤ 2*h+1 := (finish_le t h).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) h])
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (ha k _ hu) hd.le) (hb h _ hv)
      (U_nonneg regular_standard _) (mul_nonneg hd.le (mul_nonneg hA.le (poly_pos _).le))).trans
    exact le_of_eq (by ring)

lemma scale_limit (k p : ℕ) :
    Tendsto (fun t : ℕ => (Real.sqrt t / rt (free 2 k t)) ^ p) atTop (𝓝 1) := by
  have hr := (normalization.mul (rt_ratio (2*k+zeros 2))).pow p
  rw [one_mul,one_pow] at hr
  apply hr.congr'
  apply Eventually.of_forall
  intro t
  dsimp [Powers.free]
  rw [div_mul_div_cancel₀ (rt_pos _).ne']

theorem scaled_profile (c : Condition) (k h : ℕ) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ power c * mass slope 2 k t h (event c) -
      profile c t k h) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := profile_growth c
  have hu (t : ℕ) : |profile c t k h| ≤ C * poly k * poly h := by
    rw [abs_of_nonneg (profile_nonneg _ _ _ _)]
    exact hC t k h
  have ht := moving_scale (scale_limit k (power c)) (local_profile c k h)
    (Eventually.of_forall hu)
  apply ht.congr'
  apply Eventually.of_forall
  intro t
  dsimp
  rw [one_mul,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos (rt_pos _) _).ne']

end

end Collatz.SquareProfile
