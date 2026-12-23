module

public import Collatz.HigherProfile.Conditioned

/-!
# Bounded continuous tests for the standardized valuation
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

open MeasureTheory

lemma test_error {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (h₁ : ∀ k, 0 ≤ a k) (h₂ : ∀ k, 0 ≤ b k) {A : ℝ}
    {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ A) :
    |(∑' k, a k * f k) - (∑' k, b k * f k)| ≤ gap a b * A := by
  have hs (g : ℕ → ℝ) (hg : Summable g) (h₀ : ∀ k, 0 ≤ g k) :
      Summable fun k => g k * f k := by
    refine Summable.of_norm_bounded (hg.mul_right A) fun k => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h₀ k)]
    exact mul_le_mul_of_nonneg_left (hf k) (h₀ k)
  have h' := (hs a ha h₁).sub (hs b hb h₂)
  apply (mass_gap (hs a ha h₁) (hs b hb h₂)).trans
  rw [gap,gap,← tsum_mul_right]
  apply h'.abs.tsum_le_tsum _ ((ha.sub hb).abs.mul_right _)
  intro k
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)

variable {d : ℕ}

lemma first_nn (d : ℕ) (c : Condition) {t : ℕ} (ht : 0 < t) (k : ℕ) :
    0 ≤ first (law d c t) k := tsum_nonneg fun _ => law_nn ht d c _

def standardized (d t k : ℕ) :=
  (((d*k:ℕ):ℝ)-center (qd d)*t)/(spread (qd d)*√t)

/-- Convergence in law to the standard normal under the actual
conditional distribution of the parameter. -/
theorem normal (hd : 3 ≤ d) (c : Condition) {f : ℝ → ℝ} {A : ℝ}
    (hf : Continuous f) (hA : ∀ x, |f x| ≤ A) :
    Tendsto (fun t => ∑' k, first (law d c t) k * f (standardized d t k)) atTop
      (𝓝 (∫ x, phi x * f x)) := by
  have hd' : 0 < d := by omega
  have hq := (tilt_qd hd).bias
  have hg := (fine hq (qd_lt_slope hd) hd').test hf hA
  have h : Tendsto (fun t => (∑' k, first (law d c t) k * f (standardized d t k)) -
      ∑' k, massGrid (qd d) d t k * f (standardized d t k)) atTop (𝓝 0) := by
    have hh := (valuation_grid hd c).mul_const A
    rw [zero_mul] at hh
    apply small_of_abs hh
    filter_upwards [grid_active hd,eventually_gt_atTop 0] with t ht hp
    exact test_error (first_sum (law_sum _ _ _)) ht (first_nn _ _ hp)
      (grid_nn hq _ _) (fun _ => hA _)
  have ht := h.add hg
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [standard hd',standardized,massGrid]
  exact sub_add_cancel _ _

end

end Collatz.HigherProfile
