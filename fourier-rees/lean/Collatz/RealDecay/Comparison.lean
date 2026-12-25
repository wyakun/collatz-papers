module

public import Collatz.RealDecay.Event

/-!
# Passing from the block parameter to the dyadic index
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {a b d β : ℝ} {i n : ℕ}

lemma coarsen (hb : 0 < b) (ha : b ≤ a) (hn : level i = n) :
    exp (-a*n) ≤ exp b * exp (-(b/32)*i) := by
  have hi : (i:ℝ) ≤ 32 * ((n:ℝ)+1) := by
    exact_mod_cast (show i ≤ 32*(n+1) by unfold level at hn; omega)
  rw [← exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hi hb.le,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]

lemma exp_inv (n : ℕ) : 1/(v n:ℝ) = exp (-(log 2)*n) := by
  rw [neg_mul,exp_neg,mul_comm (log 2),exp_nat_mul,exp_log (by norm_num),v]
  simp

def major (d b : ℝ) := (budget d+1)*exp b

lemma major_pos (hd : 0 < d) (b : ℝ) : 0 < major d b :=
  mul_pos (add_pos (budget_pos hd) one_pos) (exp_pos _)

theorem coarse (hd : 0 < d) (hb : 0 < b) (h₁ : b ≤ log 2) (h₂ : b ≤ β/20)
    (hn : level i = n) :
    budget d / v n + exp (-(β/20)*n) ≤ major d b * exp (-(b/32)*i) := by
  rw [show budget d / v n = budget d*(1/(v n:ℝ)) by ring,exp_inv,
    major,mul_assoc (budget d+1),add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (coarsen hb h₁ hn) (budget_pos hd).le)
    (coarsen hb h₂ hn)

end

end Collatz.RealDecay
