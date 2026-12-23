module

public import Collatz.Bridge.Positive
public import Collatz.Bridge.Partition

/-!
# Summable bounds for the two ends of a strict bridge
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical Filter Rates
open scoped Topology

noncomputable section

variable {D : Line} {a b A x : ℝ} {n j : ℕ}

lemma Q_bound (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (n : ℕ) :
    D.Q D.q n x ≤ ballotCost D.q A * decay n := by
  rcases le_or_gt 0 x with h|h
  · exact Q_upper hD h hx n
  have he : D.Q D.q n x = 0 := by
    rw [Q,law]
    apply sum_eq_zero
    intro w hw
    simp only [mem_filter] at hw
    exact (not_le.mpr h (hw.2.1.nonneg.trans_eq hw.2.2)).elim
  rw [he]
  exact mul_nonneg (cost_pos hD.1 ha).le (decay_pos _).le

lemma lead_nonneg (hD : D.Regular) (k j : ℕ) (a b : ℝ) : 0 ≤ D.lead k j a b :=
  sum_nonneg fun _ _ => mul_nonneg (Q_nonneg hD _ _) (partial_nonneg hD.flip _ _)

lemma lead_bound (hD : D.Regular) (ha : 0 ≤ A) (h₁ : a ≤ A) (h₂ : b ≤ A) (k j : ℕ) :
    D.lead k j a b ≤ (stripCost D.q A * totalCost D.q A) * decay j := by
  rw [mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (part_le hD ha h₁ j)
    (total_nonneg hD.1 ha))
  rw [part,sum_mul]
  apply sum_le_sum
  intro u hu
  exact mul_le_mul_of_nonneg_left (partial_bound hD.flip ha
    (show b-a+u ≤ A by linarith [(mem_strip.mp hu).2.2]) k) (Q_nonneg hD _ _)

lemma end_nonneg (hD : D.Regular) (j l : ℕ) (a b : ℝ) :
    0 ≤ D.endPiece D.q j l a b :=
  sum_nonneg fun _ _ => mul_nonneg (Q_nonneg hD _ _) (Q_nonneg hD.flip _ _)

lemma scaled_Q (hD : D.Regular) (ha : 0 ≤ A) (hx : x ≤ A) (hj : 2*j ≤ n) :
    rt n ^ 3 * D.Q D.q (n-j) x ≤ 8 * ballotCost D.q A := by
  apply (mul_le_mul (pow_le_pow_left₀ (rt_pos _).le (rt_compare hj) 3)
    (Q_bound hD ha hx (n-j)) (Q_nonneg hD _ _)
    (pow_nonneg (mul_nonneg (by norm_num) (rt_pos _).le) 3)).trans_eq
  have hp := rt_pos (n-j)
  unfold decay
  field_simp
  ring

lemma end_bound (hD : D.Regular) (ha : 0 ≤ A) (h₁ : a ≤ A) (h₂ : b ≤ A) (hj : 2*j ≤ n) :
    rt n^3 * D.endPiece D.q j (n-j) a b ≤
      (stripCost D.q A * (8*ballotCost D.q A)) * decay j := by
  rw [mul_right_comm (stripCost D.q A)]
  have hp := cost_pos hD.1 ha
  apply le_trans _ (mul_le_mul_of_nonneg_right (part_le hD ha h₁ j) (by positivity :
    0 ≤ 8*ballotCost D.q A))
  rw [endPiece,part,strip,mul_sum,sum_mul]
  apply sum_le_sum
  intro u hu
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scaled_Q hD.flip ha
    (show b-a+u ≤ A by linarith [(mem_filter.mp hu).2.2]) hj) (Q_nonneg hD _ _)

end

end Collatz.Bridge.Line
