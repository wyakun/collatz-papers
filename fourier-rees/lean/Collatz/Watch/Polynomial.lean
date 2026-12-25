module

public import Collatz.Watch.Labels

/-!
# Polynomial label count and a telescoping bound
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

lemma tail_card (r : ℕ) :
    19^Nat.log 2 (r+1) ≤ (r+2)^5 := by
  apply le_trans (Nat.pow_le_pow_left (by decide : (19:ℕ) ≤ 2^5) (Nat.log 2 (r+1)))
  rw [← pow_mul,Nat.mul_comm 5,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega : r+1 ≠ 0)).trans (by omega)) 5

lemma label_card (r : ℕ) : Fintype.card (Label r) ≤ (r+2)^18 := by
  have h₁ : 2*box r+1 ≤ 3*(r+2)^2 := by unfold box; nlinarith [Nat.zero_le r,Nat.zero_le (r^2)]
  have h₂ : (3:ℕ)*19^2 ≤ (r+2)^11 :=
    le_trans (by decide : (3:ℕ)*19^2 ≤ 2^11) (Nat.pow_le_pow_left (by omega) _)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    pow_add 19]
  calc
    _ ≤ 3*(r+2)^2 * ((r+2)^5*19^2) :=
      Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ (tail_card r))
    _ = 3*19^2*((r+2)^7) := by ring
    _ ≤ (r+2)^11 * (r+2)^7 := Nat.mul_le_mul_right _ h₂
    _ = _ := (pow_add _ 11 7).symm

def share (r : ℕ) := 1/((r:ℝ)+1)-1/((r:ℝ)+2)

theorem step_price (r : ℕ) :
    (Fintype.card (Label r):ℝ)*(exp (-21*fee r)*2) ≤ share r := by
  let x := (r:ℝ)+2
  have hx : 0 < x := by unfold x; positivity
  have he : exp (-21*fee r) = 1/x^21 := by
    rw [neg_mul,exp_neg,show (21:ℝ) = ((21:ℕ):ℝ) by norm_num,exp_nat_mul,fee,exp_log
      (by positivity),one_div]
  rw [he]
  have hc : (Fintype.card (Label r):ℝ) ≤ x^18 := by unfold x; exact_mod_cast label_card r
  calc
    _ ≤ x^18*(1/x^21*2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2/x^3 := by field_simp
    _ ≤ share r := by
      rw [share]
      change 2/x^3 ≤ 1/((r:ℝ)+1)-1/x
      field_simp
      unfold x
      nlinarith

lemma share_sum (n : ℕ) : ∑ r ∈ range n, share r ≤ 1 := by
  have h (r : ℕ) : share r = -(1/(((r+1:ℕ):ℝ)+1)) - -(1/((r:ℝ)+1)) := by
    rw [share,Nat.cast_succ]
    ring_nf
  rw [sum_congr rfl (fun r _ => h r),sum_range_sub (fun i : ℕ => -(1/((i:ℝ)+1)))]
  simp only [Nat.cast_zero,zero_add,div_one,sub_neg_eq_add,add_le_iff_nonpos_left,neg_nonpos]
  positivity

end

end Collatz.Watch
