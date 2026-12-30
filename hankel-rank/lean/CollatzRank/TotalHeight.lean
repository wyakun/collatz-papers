module

public import CollatzRank.RankHeight
public import CollatzRank.SamplePeak
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact transfer to the sum S_N and a conditional subquadratic estimate.
No occurrence or sublinear-rank conjecture is presumed in the finite inequalities. -/

@[expose] public section
namespace CollatzRank
open Real Filter Topology
noncomputable section

def totalHeight (x : ℤ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, logb 2 (orbit x (i+1))

theorem totalHeight_nonneg {x : ℤ} (hx : 0 < x) (N : ℕ) : 0 ≤ totalHeight x N := by
  refine Finset.sum_nonneg ?_
  intro i _
  apply logb_nonneg (by norm_num)
  have := orbit_pos hx (i+1)
  exact_mod_cast (show 1 ≤ orbit x (i+1) by omega)

theorem totalHeight_le {x : ℤ} {N : ℕ} {K : ℝ} (h : ∀ j ≤ N, logb 2 (orbit x j) ≤ K) :
    totalHeight x N ≤ N*K := by
  unfold totalHeight
  simpa using (Finset.sum_le_sum (s := Finset.range N)
    (fun i hi => h (i+1) (Finset.mem_range.mp hi)) :
      (∑ i ∈ Finset.range N, logb 2 (orbit x (i+1))) ≤ ∑ _i ∈ Finset.range N, K)

theorem weighted_total_height {x : ℤ} (hx : 0 < x) (N : ℕ) :
    totalHeight x N ≤ N * (logb 2 3 * logb 2 ((x:ℝ)+1) +
       4 * logb 2 3 * minTableRank x N + 2 * logb 2 (2*(minTableRank x N:ℝ)+1)) :=
  totalHeight_le (rank_peak_height hx N)

theorem log_of_peak {x y : ℤ} (hx : 0 < x) (hy : 0 < y) {d : ℕ}
    (h : y ≤ (x+1)^3 * 2^d) :
    logb 2 y ≤ 3 * logb 2 ((x:ℝ)+1) + d := by
  have he : (y:ℝ) ≤ ((x:ℝ)+1)^3 * 2^d := by exact_mod_cast h
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hy) he
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hl
  exact_mod_cast hl

theorem log_of_integer_bound {x y : ℤ} (hx : 0 < x) (hy : 0 < y) {d : ℕ}
    (h : y+1 ≤ (x+1)^3 * 2^d) :
    logb 2 y ≤ 3 * logb 2 ((x:ℝ)+1) + d :=
  log_of_peak hx hy (by omega)

theorem sampled_total_height {x : ℤ} (hx : 0 < x) {t : ℕ → ℕ} {b N : ℕ}
    (h₀ : t 0 = 0) (hb : 1 ≤ b) (ht : ∀ i < N, t i + b ≤ t (i+1))
    (ho : ∀ i < N, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    totalHeight x (t N) ≤ (t N:ℝ) *
      (3 * logb 2 ((x:ℝ)+1) + 20 * (↑(b*observedRank x t N):ℝ)) := by
  refine totalHeight_le ?_
  intro j hj
  have h := log_of_integer_bound hx (orbit_pos hx j) (sampled_full_peak hx h₀ hb ht ho j hj)
  push_cast at h ⊢
  exact h

/-- The t_i clock, stride and sample count may all vary with the scale. -/
theorem sampled_subquadratic {x : ℤ} (hx : 0 < x)
    (t : ℕ → ℕ → ℕ) (b N : ℕ → ℕ)
    (h₀ : ∀ k, t k 0 = 0) (hb : ∀ k, 1 ≤ b k)
    (ht : ∀ k i, i < N k → t k i + b k ≤ t k (i+1))
    (ho : ∀ k i, i < N k → oddCount x (t k (i+1)) - oddCount x (t k i) ≤ b k)
    (hl : Tendsto (fun k => t k (N k)) atTop atTop)
    (hr : Tendsto (fun k => (↑(b k*observedRank x (t k) (N k)):ℝ) / t k (N k))
        atTop (𝓝 0)) :
    Tendsto (fun k => totalHeight x (t k (N k)) / (t k (N k):ℝ)^2) atTop (𝓝 0) := by
  let C := 3*logb 2 ((x:ℝ)+1)
  have hlim : Tendsto (fun k => C/(t k (N k):ℝ) +
      20*((↑(b k*observedRank x (t k) (N k)):ℝ) / t k (N k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp hl).add (hr.const_mul 20)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact div_nonneg (totalHeight_nonneg hx _) (sq_nonneg _)
  · intro k
    apply le_trans (div_le_div_of_nonneg_right
      (sampled_total_height hx (h₀ k) (hb k) (ht k) (ho k)) (sq_nonneg _))
    by_cases he : (t k (N k):ℝ) = 0
    · simp [he]
    · unfold C
      apply le_of_eq
      field_simp

end
end CollatzRank
