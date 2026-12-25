module

public import Collatz.RunCost.Append

/-!
# A bound independent of block length
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

variable {n : ℕ} {r : ℝ}

def balance (r : ℝ) (p : Record n) :=
  Real.exp (-r * cost (marked p) n) * credit (gap (marked p) n)

lemma black (p : Record n) (r : ℝ) :
    balance r (snoc p none) =
    Real.exp (-r * cost (marked p) n) * credit (gap (marked p) n + 1) := by
  rw [balance,new_cost,new_gap]
  simp

lemma white (p : Record n) (t : Fin 19 × Fin 19) (r : ℝ) :
    balance r (snoc p (some t)) =
    Real.exp (-r * cost (marked p) n) *
      (Real.exp (-r * charge (gap (marked p) n)) * credit 0) := by
  rw [balance,new_cost,new_gap,mul_add,Real.exp_add,mul_assoc]
  rfl

lemma one_letter (p : Record n) (hr : 12 ≤ r) :
    ∑ t : Tag, balance r (snoc p t) ≤ balance r p := by
  rw [Fintype.sum_option,black]
  simp only [white,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [show (19:ℝ)*19=361 by norm_num,
    mul_left_comm (361:ℝ), ← mul_add,balance]
  exact mul_le_mul_of_nonneg_left (transition hr _) (Real.exp_pos _).le

theorem prefixes (hr : 12 ≤ r) (n : ℕ) : ∑ p : Record n, balance r p ≤ 2 := by
  induction n with
  | zero =>
    simp [balance,cost,gap,credit_zero]
  | succ n ih =>
    rw [sum_snoc]
    exact (sum_le_sum (fun p _ => one_letter p hr)).trans ih

theorem record_sum (hr : 12 ≤ r) (n : ℕ) :
    ∑ p : Record n, Real.exp (-r * cost (marked p) n) ≤ 2 :=
  (sum_le_sum (fun p _ => le_mul_of_one_le_right (Real.exp_pos _).le
    (credit_ge (gap (marked p) n)))).trans (prefixes hr n)

end

end Collatz.RunCost
