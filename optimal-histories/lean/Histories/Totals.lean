module

public import Histories.Results
public import Histories.FullRows

/-! Two scalar versions of the conjecture and an explicit gap between successive upper bounds. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

theorem decrease_gap {K : ℝ} (hK : 27 ≤ K) (hn : 0 < n) :
    loss n + size n/4000 < corrected K n - corrected K (n+1) := by
  have hs := size_step hn
  have hd := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr
    (hs.trans (mul_le_of_le_one_left (size_nn _) ratio_lt.le)))
  unfold ratio at hs
  unfold corrected
  linarith only [hd,hs,births_upper hn,mean_bound (Nat.succ_pos n),size_pos hn,balance n]

theorem corrected_inf {K : ℝ} (hK : 27 ≤ K) :
    (⨅ n : ℕ, corrected K (n+1)) = excess := by
  have h : Antitone (fun n : ℕ => corrected K (n+1)) :=
    antitone_nat_of_succ_le (fun n => (corrected_decreases hK (Nat.succ_pos n)).le)
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (corrected_limit K)
  exact (isGLB_of_tendsto_atTop h ht).csInf_eq (Set.range_nonempty _)

theorem infimum_iff {K : ℝ} (hK : 27 ≤ K) :
    (⨅ n : ℕ, corrected K (n+1)) = 0 ↔ CollatzConjecture := by
  rw [corrected_inf hK,excess_iff]

theorem product_eq (n : ℕ) : ∏ y ∈ rows n, factor n y = exp (board n) := by
  rw [board,Real.exp_sum]
  exact prod_congr rfl (fun y hy => factor_eq (mem_rows.mp hy).2 _)

theorem product_limit :
    Tendsto (fun n => ∏ y ∈ rows n, factor n y) atTop (𝓝 (exp total)) := by
  simp only [product_eq]
  exact board_limit.rexp

theorem product_iff :
    Tendsto (fun n => ∏ y ∈ rows n, factor n y) atTop (𝓝 (4/3)) ↔ CollatzConjecture := by
  constructor
  · intro h
    have he := tendsto_nhds_unique product_limit h
    have hl := congrArg log he
    rw [log_exp] at hl
    exact excess_iff.mp (sub_eq_zero.mpr hl)
  intro h
  have he : total = log (4/3) := sub_eq_zero.mp (excess_iff.mpr h)
  simpa only [he,exp_log (by norm_num : (0:ℝ)<4/3)] using product_limit

theorem least_nontrivial_iff :
    (∀ x, 1 < x → ∃ n > 0, ¬Win n x) ↔ CollatzConjecture := by
  rw [← not_iff_not, failure_iff]
  simp [Permanent]

end
end Collatz.Histories
