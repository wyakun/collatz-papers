module

public import Collatz.RunCost.Gaps

/-!
# Block costs under a restart
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

lemma restarted (w : ℕ → Bool) (m j : ℕ) : gap (shift w m) j ≤ gap w (m+j) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [gap,← Nat.add_assoc,gap,shift]
    split <;> omega

lemma restart_bill (w : ℕ → Bool) (m j : ℕ) : bill (shift w m) j ≤ bill w (m+j) := by
  rw [bill,bill,shift]
  split
  · exact charge_mono (restarted w m j)
  exact le_rfl

theorem restart (w : ℕ → Bool) (m n : ℕ) :
    cost w m + cost (shift w m) n ≤ cost w (m+n) := by
  unfold cost
  rw [sum_range_add]
  exact add_le_add le_rfl (sum_le_sum fun j _ => restart_bill w m j)

lemma cut_sum (w : ℕ → Bool) (L q : ℕ) :
    ∑ i ∈ range q, cost (shift w (i*L)) L ≤ cost w (q*L) := by
  induction q with
  | zero => simp [cost]
  | succ q ih =>
    rw [sum_range_succ,Nat.succ_mul]
    exact (add_le_add ih le_rfl).trans (restart _ _ _)

theorem budget (w : ℕ → Bool) {L q H : ℕ} (h : q*L ≤ H) :
    ∑ i ∈ range q, cost (shift w (i*L)) L ≤ cost w H :=
  (cut_sum w L q).trans (mono w h)

lemma charge_lower (g : ℕ) : Real.log ((g:ℝ)+2) ≤ charge g := by
  have h : (g:ℝ)+2 ≤ 2*(1+g:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) g]
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),charge]
  exact add_le_add (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) le_rfl

lemma length_product {g n : ℕ} (h : g ≤ n) :
    ((n+1:ℕ):ℝ)+1 ≤ (((n-g:ℕ):ℝ)+1) * ((g:ℝ)+2) := by
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  nlinarith only [e,Nat.cast_nonneg (α := ℝ) g,mul_nonneg (sub_nonneg.mpr e)
    (Nat.cast_nonneg (α := ℝ) g)]

theorem paid_length (w : ℕ → Bool) (n : ℕ) :
    Real.log (((n-gap w n:ℕ):ℝ)+1) ≤ cost w n := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [gap,cost_succ,bill]
    split
    · rw [Nat.sub_zero]
      refine (Real.log_le_log (by positivity) (length_product (gap_le w n))).trans ?_
      rw [Real.log_mul (by positivity) (by positivity)]
      exact add_le_add ih (charge_lower _)
    · simpa only [Nat.succ_sub_succ_eq_sub,add_zero] using ih

end

end Collatz.RunCost
