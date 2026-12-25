module

public import Collatz.BinaryExit.Indices

/-!
# Exponential decay on dyadic scales
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p β d b a : ℝ} {n H : ℕ}

lemma test_exp (hb : 0 < b) (ha : b ≤ a) (i : ℕ) :
    exp (-a*testLength i) ≤ exp b * exp (-(b/512)*i) := by
  have hi : (i:ℝ) ≤ 512 * ((testLength i:ℝ) + 1) := by
    exact_mod_cast (show i ≤ 512 * (testLength i+1) by unfold testLength; omega)
  rw [← exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hi hb.le,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (testLength i))]

lemma test_pow (hb : 0 < b) (ha : b ≤ 1/10) (i : ℕ) :
    (9/10:ℝ)^testLength i ≤ exp b * exp (-(b/512)*i) := by
  refine le_trans ?_ (test_exp hb ha i)
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1/10))]) _

theorem binary (hd : 0 < d) (hp : d ≤ p) (hp' : p ≤ 1-d) (hβ : 0 < β)
    (h0 : 0 < b) (h1 : b ≤ 1/10) (h2 : b ≤ β/4)
    (hn : 6*H ≤ n) (u e : ℕ) (k : ℤ) (i : ℕ) :
    E p (fun x : Bits n => lost β H i k (grid u e x)) ≤
      (factor d + 1)*exp b * exp (-(b/512)*i) := by
  refine (lost_bound hd hp hp' hβ hn u e k i).trans ?_
  rw [mul_assoc (factor d + 1),add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (test_pow h0 h1 i) (factor_pos hd).le)
    (test_exp h0 h2 i)

end

end Collatz.BinaryExit
