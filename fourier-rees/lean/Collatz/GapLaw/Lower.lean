module

public import Collatz.GapLaw.Mass

/-!
# One-sided conditioning loss, uniform in the mean
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

def radius (u : ℝ) (s : ℕ) := ((2:ℝ)^u)^s

def cutBase (ε u : ℝ) := (2:ℝ)^u * (2/(2+ε))

def small (u : ℝ) (s n : ℕ) := (n:ℝ) < u*s

def bad (μ u : ℝ) (s n : ℕ) :=
  if small u s n then mass μ s n else 0

variable {μ ε u v : ℝ} {s : ℕ}

lemma radius_eq (u : ℝ) (s : ℕ) : radius u s = (2:ℝ)^(u*s) :=
  (rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm

theorem radius_mono (hu : u ≤ v) (s : ℕ) : radius u s ≤ radius v s := by
  rw [radius_eq,radius_eq]
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg s))

theorem radius_pos (u : ℝ) (s : ℕ) : 0 < radius u s := by unfold radius; positivity

lemma radius_large (hu : 0 ≤ u) (s : ℕ) : 1 ≤ radius u s := by
  simpa only [radius,rpow_zero,one_pow] using radius_mono hu s

lemma majorant {n : ℕ} (h : small u s n) : 1 ≤ radius u s * (1/2:ℝ)^n := by
  rw [one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity),radius_eq,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt h)

lemma bad_mass (hm : 1 < μ) (hs : 0 < s) (u : ℝ) :
    Summable (bad μ u s) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (normalized hm hs).summable
  all_goals unfold bad; split <;> simp [nonneg hm]

theorem lower_tail (he : 0 < ε) (hm : 1+ε ≤ μ) (hs : 0 < s) (u : ℝ) :
    (∑' n, bad μ u s n) ≤ cutBase ε u ^ s := by
  have h : 1 < μ := by linarith
  have ht := (half h hs).mul_left (radius u s)
  refine ((bad_mass h hs u).tsum_le_tsum ?_ ht.summable).trans ?_
  · intro n
    rw [bad,mul_left_comm]
    split
    next hh => exact le_mul_of_one_le_right (nonneg h s n) (majorant hh)
    exact mul_nonneg (nonneg h s n) (mul_nonneg (radius_pos _ _).le (by positivity))
  rw [ht.tsum_eq,cutBase,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) s) (radius_pos u s).le

end

end Collatz.GapLaw
