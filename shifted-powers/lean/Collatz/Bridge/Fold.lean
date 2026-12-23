module

public import Collatz.Bridge.Majorant
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Folding finite convolutions

For even n the middle index belongs to the first sum only.
For any retained pair of indices from the two sums, their sum
is strictly less than n.
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Filter Rates
open scoped Topology

def front (n : ℕ) := n/2+1

def rear (n : ℕ) := (n+1)/2

lemma front_rear (n : ℕ) : front n + rear n = n+1 := by unfold front rear; omega

lemma front_le {j n : ℕ} (h : j < front n) : j ≤ n-j := by unfold front at h; omega

lemma rear_le {j n : ℕ} (h : j < rear n) : j ≤ n-j := by unfold rear at h; omega

lemma front_short {j n : ℕ} (h : j < front n) : 2*j ≤ n := by unfold front at h; omega

lemma rear_short {j n : ℕ} (h : j < rear n) : 2*j ≤ n := by unfold rear at h; omega

lemma no_overlap {j l n : ℕ} (hj : j < front n) (hl : l < rear n) : j+l < n := by
  unfold front at hj
  unfold rear at hl
  omega

theorem split_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), f i =
      (∑ j ∈ range (front n), f j) + ∑ l ∈ range (rear n), f (n-l) := by
  rw [← front_rear n,sum_range_add,← sum_range_reflect (fun i => f (front n+i))]
  congr 1
  apply sum_congr rfl
  intro l hl
  have := mem_range.mp hl
  exact congrArg f (by have := front_rear n; omega)

lemma front_grows : Tendsto front atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (2*j)] with n hn
  unfold front
  omega

lemma rear_grows : Tendsto rear atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (2*j)] with n hn
  unfold rear
  omega

lemma sub_grows (j : ℕ) : Tendsto (fun n : ℕ => n-j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (j+k)] with n hn
  omega

lemma rt_compare {n j : ℕ} (h : 2*j ≤ n) : rt n ≤ 2*rt (n-j) := by
  have he : (n:ℝ)+1 ≤ 4*((↑(n-j):ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 4*((n-j)+1) by omega)
  nlinarith [rt_pos n, rt_pos (n-j), rt_sq n, rt_sq (n-j)]

lemma rt_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => rt n / rt (n-j)) atTop (𝓝 1) := by
  have ht := (tendsto_natCast_atTop_iff (R := ℝ)).mpr (sub_grows j)
  have h := ((ht.atTop_add (tendsto_const_nhds (x := 1))).const_div_atTop (j:ℝ)).const_add 1
  have hv := h.sqrt
  rw [add_zero,Real.sqrt_one] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [rt,rt,← Real.sqrt_div (by positivity)]
  congr 1
  have h₀ : 0 < (↑(n-j):ℝ)+1 := by positivity
  field_simp
  rw [Nat.cast_sub hn]
  ring

variable {I : Type*} {F : Filter I}

/-- Both moving sums have the same truncation. Their pointwise
difference tends to zero, with a common summable majorant. -/
theorem compare_sums {k : I → ℕ} (hk : Tendsto k F atTop)
    (f g : I → ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i j, j < k i → |f i j - g i j| ≤ C*decay j)
    (hl : ∀ j, Tendsto (fun i => f i j - g i j) F (𝓝 0)) :
    Tendsto (fun i => (∑ j ∈ range (k i), f i j) - ∑ j ∈ range (k i), g i j) F (𝓝 0) := by
  let diff (i : I) (j : ℕ) := if j < k i then f i j - g i j else 0
  have hh (j : ℕ) : Tendsto (fun i => diff i j) F (𝓝 0) := by
    apply (hl j).congr'
    filter_upwards [hk.eventually (eventually_gt_atTop j)] with i hi
    simp [diff,hi]
  have hv : ∀ᶠ i in F, ∀ j, ‖diff i j‖ ≤ C*decay j := by
    apply Eventually.of_forall
    intro i j
    by_cases h : j < k i
    · simpa [diff,h,Real.norm_eq_abs] using hb i j h
    · simpa [diff,h] using mul_nonneg hc (decay_pos j).le
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (decay_sum.mul_left C) hh hv
  rw [tsum_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  dsimp
  rw [tsum_eq_sum (s := range (k i)),← sum_sub_distrib]
  · apply sum_congr rfl
    intro j hj
    exact ite_eq_left (mem_range.mp hj)
  · intro j hj
    simp [diff,mt mem_range.mpr hj]

end Collatz.Bridge
