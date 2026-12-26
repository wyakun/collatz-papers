module

public import Collatz.Rates.Ballot
public import Collatz.Rates.Rotations
public import Collatz.Rates.Slope

/-!
# Critical binary bridges before inverse selection

At a fixed shortcut duration S the product mass of a gap word with n
positive gaps is exactly the Bernoulli mass of its S input bits. The
following results concern nonnegative binary paths, before any restriction
on the affine offset or inverse competitors.
-/

@[expose] public section

namespace Collatz.B2

open Rates Real

noncomputable section

def walk {S : ℕ} (w : Bits S) (t : ℕ) :=
  (ones w t : ℝ) * log 3 - (t : ℝ) * log 2

def nonnegativeEnd (n : ℕ) {S : ℕ} (w : Bits S) :=
  count w = n ∧ Above slope 1 0 w

theorem walk_eq {S : ℕ} (w : Bits S) (t : ℕ) :
    walk w t = height slope 1 w t * log 3 := by
  have h : 0 < log 3 := log_pos (by norm_num)
  unfold walk height Rates.slope
  field_simp

theorem nonnegative_starts_odd {S n : ℕ} (w : Bits (S+1))
    (hw : nonnegativeEnd n w) : w 0 = true := by
  have H := hw.2 1 (Nat.succ_pos _)
  have he := ones_succ w (Nat.succ_pos S)
  have hc : 0 < (ones w 1 : ℝ) := by
    simp only [height, zero_add, one_mul, Nat.cast_one] at H
    linarith [slope_bias.1]
  have ht : 0 < ones w 1 := by exact_mod_cast hc
  have ho : ones w 1 = (w 0).toNat := by simpa using he
  rw [ho] at ht
  cases e : w 0 <;> simp [e] at *

/-- A local bracket at a compatible positive endpoint. The lower bound
is useful when n - S*slope is bounded away from zero. -/
theorem bridge_bounds {n S : ℕ} {C : ℝ}
    (hend : 0 ≤ (n:ℝ) - S*slope)
    (hC : |(n:ℝ) - ((S:ℝ)+1)*slope| ≤ C)
    (hS : 32*C ≤ varBit slope * rt S) :
    let b := (n:ℝ) - S*slope
    let p := prob slope (fun w : Bits S => nonnegativeEnd n w)
    b ≤ 32 * (p * rt S ^ 3) ∧
    p * rt S ^ 3 ≤ 72 * (b+1) / varBit slope ^ 3 := by
  let b := (n:ℝ) - S*slope
  let p := prob slope (fun w : Bits S => nonnegativeEnd n w)
  have hr : b * atom slope S n ≤ S * p := by
    apply rotation_bound slope_bias slope_bias (Or.inl rfl)
      (fun w : Bits S => count w = n)
    · intro u v e
      rw [e]
    intro w hw
    simp [height, ← show count w = ones w S from rfl, hw, b]
  have hl := atom_lower slope_bias hC hS
  have hpos : 0 ≤ p := prob_nonneg slope_bias _
  have hup : p ≤ prob slope (fun w : Bits S => Bridge slope 0 b w) := by
    apply prob_mono slope_bias
    intro w hw
    exact ⟨hw.2, by simp [height, ← show count w = ones w S from rfl, hw.1, b]⟩
  constructor
  · change b ≤ 32 * (p * rt S ^ 3)
    rw [pow_succ, rt_sq]
    have ht := rt_pos S
    linarith only [mul_le_mul_of_nonneg_left hl hend,
      mul_le_mul_of_nonneg_right hr ht.le, mul_nonneg hpos ht.le]
  · apply (mul_le_mul_of_nonneg_right hup (pow_nonneg (rt_pos S).le 3)).trans
    simpa only [zero_add, mul_one] using ballot slope_bias le_rfl hend S

end

end Collatz.B2
