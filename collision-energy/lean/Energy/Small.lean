module

public import Energy.Projection.Deficit
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The first two full-resolution comparisons, by the finite recursion. -/

namespace Energy.Small
noncomputable section

lemma tabulate {d : ℕ} {r : ℝ} {f g h : Row} (hr : 0 < r) (hu : r < 1)
    (hf : Level d f) (hg : Level (d+1) g) (hs : Step r f g)
    (hh : Level (d+1) h)
    (check : ∀ v < 3^(d+1), h v = r * h (2*v) + 3*(1-r) * branch f v) :
    g = h := by
  apply step_unique hr.le hu hg hh hs
  intro v
  have hv : v % 3^(d+1) ≡ v [MOD 3^(d+1)] := Nat.mod_modEq _ _
  have hm : h (2*(v%3^(d+1))) = h (2*v) := congr_periodic hh (hv.mul_left 2)
  exact (congr_periodic hh hv).symm.trans ((check _ (Nat.mod_lt _ (by positivity))).trans
    (by rw [hm, congr_periodic (periodic_branch hf) hv]))

def first (a : ℝ) (v : ℕ) : ℝ := if v%3 = 0 then 0 else if v%3 = 1 then a else 3-a

def second (a b c d e f : ℝ) (v : ℕ) : ℝ :=
  let j := v%9
  if j = 1 then a else if j = 2 then b else if j = 4 then c else
  if j = 5 then d else if j = 7 then e else if j = 8 then f else 0

lemma first_level (a : ℝ) : Level 1 (first a) := by
  intro v
  simp [first]

lemma second_level (a b c d e f : ℝ) : Level 2 (second a b c d e f) := by
  intro v
  change second a b c d e f (v+9) = _
  simp [second]

lemma first_rows : rho 1 = first 1 ∧ tilt 1 = first (3/5) := by
  constructor
  · apply tabulate (by norm_num) (by norm_num) (rho_periodic 0) (rho_periodic 1)
      (rho_step 0) (first_level _)
    intro v hv
    change v < 3 at hv
    have h (i : ℕ) : rho 0 i = 1 := by simp [rho, table]
    interval_cases v <;> norm_num [first, branch, h]
  · apply tabulate (by norm_num) (by norm_num) (tilt_level 0) (tilt_level 1)
      (tilt_step 0) (first_level _)
    intro v hv
    change v < 3 at hv
    interval_cases v <;> norm_num [first, branch, tilt_zero]

lemma second_rows :
    rho 2 = second (8/7) (16/7) (11/7) (4/7) (2/7) (22/7) ∧
    tilt 2 = second (192/455) (768/455) (123/91) (48/455) (12/455) (492/91) := by
  constructor
  · apply tabulate (by norm_num) (by norm_num) (rho_periodic 1) (rho_periodic 2)
      (rho_step 1) (second_level _ _ _ _ _ _)
    intro v hv
    change v < 9 at hv
    interval_cases v <;> norm_num [first_rows.1, branch, pre, first, second]
  · apply tabulate (by norm_num) (by norm_num) (tilt_level 1) (tilt_level 2)
      (tilt_step 1) (second_level _ _ _ _ _ _)
    intro v hv
    change v < 9 at hv
    interval_cases v <;> norm_num [first_rows.2, branch, pre, first, second]

/-- The single-digit identity in Avitia's comparison follows at once
from the exact square transfer and the projection of one tilted step. -/
theorem one_digit (d : ℕ) :
    observed 1 d = (fun v => collision (d+1) * tilt 1 v) ∧ totalVariation 1 d = 0 := by
  have h := quadratic_level (rho_periodic d) (rho_periodic (d+1))
  have hc : collision (d+1) = rowMean d (quadratic (rho d) (rho (d+1))) := by
    change rowMean (d+1) (densitySq (d+1)) = _
    rw [density_step]
    exact mean_send (by norm_num) (by norm_num) h
  have he : observed 1 d = (fun v => collision (d+1) * tilt 1 v) := by
    rw [observed, density_step, hc]
    exact walk_project 1 h
  refine ⟨he, ?_⟩
  have hp := zero_lt_one.trans_le (collision_one_le (d+1))
  have ht (v : ℕ) : observed 1 d v / collision (d+1) = tilt 1 v := by
    rw [he]
    exact mul_div_cancel_left₀ _ hp.ne'
  simp [totalVariation, gap, ht, rowMean]

theorem comparison :
    collision 1 = 5/3 ∧ totalVariation 1 0 = 0 ∧
    collision 2 = 15/7 ∧ totalVariation 2 0 = 272/2457 := by
  have one : collision 1 = 5/3 := by
    norm_num [collision, rowMean, first_rows.1, first, Finset.sum_range_succ]
  have two : collision 2 = 15/7 := by
    norm_num [collision, rowMean, second_rows.1, second, Finset.sum_range_succ]
  refine ⟨one, ?_, two, ?_⟩
  · norm_num [totalVariation, observed_zero, one, gap, densitySq, rowMean, first_rows.1,
      first_rows.2, first, Finset.sum_range_succ]
  · norm_num [totalVariation, observed_zero, two, gap, densitySq, rowMean, second_rows.1,
      second_rows.2, second, Finset.sum_range_succ]

end
end Energy.Small
