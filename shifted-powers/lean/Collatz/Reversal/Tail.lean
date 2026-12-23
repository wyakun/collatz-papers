module

public import Collatz.Reversal.Exponential

/-!
# A bound on all suffix lengths at once
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

variable {q : ℝ}

lemma avoid_loss (hq : Bias q) (hl : q < slope) (u : ℝ) (n : ℕ) :
    1-avoid q u n ≤ price q u := by
  induction n generalizing u with
  | zero =>
    by_cases h : 0 < u
    · rw [avoid_zero _ h,sub_self]
      exact (price_pos _ _).le
    rw [avoid_closed _ (not_lt.mp h),sub_zero]
    exact price_closed hl (not_lt.mp h)
  | succ n ih =>
    by_cases h : 0 < u
    · rw [avoid_step q h n]
      apply le_trans _ (price_drop hq hl u)
      linarith only [mul_le_mul_of_nonneg_left (ih (u+slope-1)) hq.1.le,
        mul_le_mul_of_nonneg_left (ih (u+slope)) hq.compl.1.le]
    rw [avoid_closed _ (not_lt.mp h),sub_zero]
    exact price_closed hl (not_lt.mp h)

theorem psi_loss (hq : Bias q) (hl : q < slope) (u : ℝ) :
    1-psi q u ≤ price q u :=
  le_of_tendsto ((psi_limit hq u).const_sub 1)
    (Eventually.of_forall fun _ => avoid_loss hq hl u _)

lemma psi_pos (hq : Bias q) (hl : q < slope) {u : ℝ} (hu : 0 < u) :
    0 < psi q u := by
  have hg : 0 < gap q := sub_pos.mpr hl
  have hh : price q u < 1 := exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hg hu))
  linarith [psi_loss hq hl u]

theorem loss_total (hq : Bias q) (hl : q < slope) (u : ℝ) (z N : ℕ) :
    ∑ i ∈ range N, loss q u z i ≤ 1/(1-q) * price q u := by
  have h₀ : 0 ≤ 1/(1-q) := div_nonneg zero_le_one hq.compl.1.le
  induction N generalizing u z with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg h₀ (price_pos _ _).le
  | succ N ih =>
    by_cases h : 0 < u
    · rw [sum_range_succ',show loss q u z 0 = 0 by rw [loss,cross_start _ h,sub_self],add_zero]
      apply (sum_le_sum (fun i (_ : i ∈ range N) => loss_step hq h z i)).trans
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hq.1.le)
        (mul_le_mul_of_nonneg_left (ih _ _) hq.compl.1.le)).trans ?_
      convert mul_le_mul_of_nonneg_left (price_drop hq hl u) h₀ using 1
      ring
    exact ((sum_le_sum (fun i (_ : i ∈ range (N+1)) => loss_hit hq u z i)).trans
      (waiting_upper hq z _)).trans (le_mul_of_one_le_right h₀ (price_closed hl (not_lt.mp h)))

end

end Collatz.Reversal
