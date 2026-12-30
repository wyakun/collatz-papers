module

public import Energy.Height

@[expose] public section

/-! The ordinary distribution function under collision weighting.
The value assigned to the logarithm on a zero cell has no effect. -/

namespace Energy.Height
noncomputable section
open Real

def logCDF (n : ℕ) (t : ℝ) :=
  rowMean n (fun i => if log (rho n i) / n ≤ t then rho n i ^ 2 else 0) / collision n

def uniformCDF (t : ℝ) := min (max t 0) drift / drift

def logDistance (n : ℕ) := ⨆ t : ℝ, |logCDF n t - uniformCDF t|

theorem log_cdf_sum {n : ℕ} (hn : 0 < n) (t : ℝ) :
    logCDF n t + survivor n (t*n) = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc := zero_lt_one.trans_le (collision_one_le n)
  rw [logCDF, survivor, above, ← add_div, ← mean_add, div_eq_iff hc.ne', one_mul]
  unfold collision
  congr 1
  funext i
  rcases (rho_nonneg n i).eq_or_lt with hz | hp
  · simp [← hz]
  simp only [div_le_iff₀ hn', log_le_iff_le_exp hp]
  rcases le_or_gt (rho n i) (exp (t*n)) with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h),add_zero]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h,zero_add]

theorem uniform_cdf_sum {n : ℕ} (hn : 0 < n) (t : ℝ) :
    uniformCDF t + reference n (t*n) = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := drift_pos
  rw [reference, ← zero_mul (n:ℝ),
    ← max_mul_of_nonneg _ _ hn'.le, ← sub_mul,
    ← max_mul_of_nonneg _ _ hn'.le, mul_div_mul_right _ _ hn'.ne', uniformCDF,
    ← add_div, div_eq_iff hp.ne', one_mul]
  cases le_total (max t 0) drift with
  | inl h => rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
  | inr h => rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]

theorem log_distance_eq {n : ℕ} (hn : 0 < n) : logDistance n = kolmogorov n := by
  have he : ∀ t : ℝ, |logCDF n t - uniformCDF t| = distance n (t*n) := by
    intro t
    rw [distance, abs_sub_comm]
    congr 1
    linarith [log_cdf_sum hn t, uniform_cdf_sum hn t]
  have hs : Function.Surjective (fun t : ℝ => t*n) :=
    fun x => ⟨x/n, div_mul_cancel₀ x (by positivity)⟩
  simp only [logDistance,he,kolmogorov,iSup]
  exact congrArg sSup (hs.range_comp (distance n))

end
end Energy.Height
