module

public import CollatzRank.Shortcut
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Pointwise logarithmic peak bound. The width may include trailing zeroes. -/

@[expose] public section
namespace CollatzRank

open Real

private theorem log_two_pow (n : ℕ) : logb 2 ((2:ℝ)^n) = n := by
  rw [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

theorem orbit_log_bound {x : ℤ} (hx : 0 < x) (i : ℕ) :
    logb 2 (orbit x i) ≤ logb 2 ((x:ℝ)+1) + (logb 2 3 - 1) * i := by
  have hn : (0:ℝ) < orbit x i := by exact_mod_cast orbit_pos hx i
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have h : (2:ℝ)^i * ((orbit x i:ℝ)+1) ≤ 3^i * ((x:ℝ)+1) := by
    exact_mod_cast orbit_growth hx i
  have h₀ : (2:ℝ)^i * orbit x i ≤ 3^i * ((x:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h
  have h₁ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h₀
  rw [logb_mul (by positivity) hn.ne', log_two_pow,
      logb_mul (by positivity) (by positivity), logb_pow] at h₁
  linarith

/-- for every index up to and including the terminal state, on either table. -/
theorem shortcut_peak_height (o : Bool) {x : ℤ} (hx : 0 < x)
    {N d : ℕ} {p : List ℤ} (hlen : p.length = d+1) (hp : 0 < weight p)
    (recP : ∀ t < N-d, applyAt p (table x o) t = 0) :
    ∀ j ≤ N, logb 2 (orbit x j) ≤
      logb 2 3 * (logb 2 ((x:ℝ)+1) + d) + logb 2 (weight p) := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hp' : (1:ℝ) ≤ weight p := by exact_mod_cast (show 1 ≤ weight p by omega)
  have hp₀ : (0:ℝ) < weight p := by linarith
  have h₀ := logb_nonneg hb (show 1 ≤ (x:ℝ)+1 by linarith)
  have hB := logb_nonneg hb hp'
  have hγ := logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  rw [logb_self_eq_one hb] at hγ
  have hγ' := logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 3)
      (by norm_num : (3:ℝ) ≤ 2^2)
  rw [log_two_pow] at hγ'
  norm_num at hγ'
  intro j hj
  have hd₀ : (0:ℝ) ≤ d := by positivity
  have early (h : (j:ℝ) ≤ 2*d + logb 2 ((x:ℝ)+1) + logb 2 (weight p)) :
      logb 2 (orbit x j) ≤ logb 2 3 * (logb 2 ((x:ℝ)+1) + d) + logb 2 (weight p) := by
    refine (orbit_log_bound hx j).trans ?_
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hγ),
      mul_nonneg (sub_nonneg.mpr hγ') (add_nonneg hd₀ hB)]
  by_cases he : j ≤ d
  · exact early (by linarith [show (j:ℝ) ≤ d by exact_mod_cast he])
  have hd : d < N := by omega
  rcases shortcut_alternative o hx hd hlen hp recP with h | h
  · have hi : (2:ℝ)^(N-d) ≤ (weight p:ℝ) * (2^d * ((x:ℝ)+1)) := by exact_mod_cast h
    have hs := logb_le_logb_of_le hb (by positivity) hi
    rw [log_two_pow, Nat.cast_sub hd.le, logb_mul hp₀.ne' (by positivity),
        logb_mul (by positivity) (by positivity), log_two_pow] at hs
    exact early (by linarith [show (j:ℝ) ≤ N by exact_mod_cast hj])
  · have hn : (0:ℝ) < orbit x j := by exact_mod_cast orbit_pos hx j
    have hi : (orbit x j:ℝ) ≤ 3^d * (weight p:ℝ) := by exact_mod_cast h j (by omega) hj
    have hs := logb_le_logb_of_le hb hn hi
    rw [logb_mul (by positivity) hp₀.ne', logb_pow] at hs
    linarith [mul_nonneg (show 0 ≤ logb 2 3 by linarith) h₀]

end CollatzRank
