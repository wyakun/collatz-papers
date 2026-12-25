module

public import Collatz.Watch.Dyadic

/-!
# The price of one scale
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {β p b C : ℝ}

theorem scale_sum (hb : 0 < b) (β : ℝ) (H : ℕ) (k : ℤ) (g : Grid) :
    initial β (b/4) H k g ≤
      ∑ i ∈ range (2*H+1), rate b i * oneScale β H i k g := by
  have hn (i : ℕ) (_ : i ∈ range (2*H+1)) : 0 ≤ rate b i * oneScale β H i k g :=
    mul_nonneg (exp_pos _).le (oneScale_nn _ _ _ _ _)
  by_cases he : cut g k H < 2*H
  · let i := Nat.log 2 (cut g k H+1)
    have hi : i ∈ range (2*H+1) :=
      mem_range.mpr (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
    apply le_trans _ (single_le_sum hn hi)
    rw [initial,ite_eq_left he,oneScale,ite_eq_left (And.intro he (rfl : Nat.log 2 _ = i)),
      rate,← exp_add]
    apply exp_le_exp.mpr
    have ht : fee (cut g k H) ≤ (i:ℝ)+1 := fee_bound _
    linarith only [mul_le_mul_of_nonneg_left ht hb.le]
  rw [initial,ite_eq_right he]
  exact sum_nonneg hn

lemma charge_price (b C : ℝ) (i : ℕ) :
    rate b i * (C*exp (-b*i)) =
      C*exp (b/2) * exp (-(b/2))^i := by
  rw [rate,mul_left_comm,← exp_nat_mul,mul_assoc C,← exp_add,← exp_add]
  ring_nf

lemma geometric {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (n : ℕ) :
    ∑ i ∈ range n, z^i ≤ 1/(1-z) := by
  rw [le_div_iff₀ (by linarith),mul_sub,mul_one,sum_mul]
  have h := sum_range_sub (fun i => z^i) n
  simp only [pow_succ,pow_zero,sum_sub_distrib] at h
  linarith only [h,pow_nonneg hz n]

end

end Collatz.Watch
