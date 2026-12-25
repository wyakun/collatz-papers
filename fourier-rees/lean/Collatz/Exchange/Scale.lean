module

public import Collatz.Exchange.Blocks

/-!
# Budgets measured by the number of ones
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

/-- There are n free letters with s−1 ones. -/
structure Row (p : ℝ) (n s : ℕ) : Prop where
  bias : Bias p
  large : 2 ≤ s
  size : s ≤ n
  mean : p*n+1 = s

variable {n s r i : ℕ} {p : ℝ}

lemma Row.mean_le (h : Row p n s) : p*n ≤ s := by linarith [h.mean]

lemma Row.twice (h : Row p n s) : (s:ℝ) ≤ 2*(p*n) := by
  have : (2:ℝ) ≤ s := by exact_mod_cast h.large
  linarith [h.mean]

lemma level_floor (hn : 2*2^(r+1) ≤ n) (hi : i < r) :
    n ≤ (2*2^(r+1))*level n i := by
  have hh : 2^(i+2) ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := Nat.mod_lt n (by positivity : 0 < (2:ℕ)^(i+2))
  have h₂ := Nat.mod_add_div n (2^(i+2))
  have h₃ := Nat.mul_le_mul_right (level n i) hh
  have ht : n < 2^(r+1)+2^(r+1)*level n i := by
    unfold level at *
    omega
  rw [mul_assoc]
  omega

lemma Row.budget (h : Row p n s) (hs : 2*2^(r+1) ≤ s) (hi : i < r) :
    4*margin r*s ≤ p*level n i := by
  have hh : (n:ℝ) ≤ 2*2^(r+1)*(level n i:ℝ) := by
    exact_mod_cast level_floor (hs.trans h.size) hi
  have ht := h.twice.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh h.bias.1.le) two_pos.le)
  rw [margin]
  field_simp
  linarith only [ht]

lemma Row.at_most (h : Row p n s) (i : ℕ) : p*level n i ≤ s := by
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self n _)) h.bias.1.le).trans
    h.mean_le

lemma Row.enough (h : Row p n s) (hs : 2*2^(r+1) ≤ s) (hi : i < r) :
    4*margin r*s ≤ level n i :=
  (h.budget hs hi).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h.bias.2.le)

end

end Collatz.Exchange
