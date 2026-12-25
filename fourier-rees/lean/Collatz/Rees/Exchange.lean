module

public import Collatz.Rees.Digits
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Balanced representatives in an adjacent exchange

In this file the length L before the exchange is written l+1.
The argument l is the number of positions still available after
the one has moved. The strict binary bound requires l ≥ 1.
-/

@[expose] public section

namespace Collatz.Rees

def deltaW (i l : ℕ) : ℤ := (w i l : ℤ) - w i (l+1)

def deltaZ (i l : ℕ) : ℤ := 2 * (z i l : ℤ) - z i (l+1)

lemma double_residue (i l : ℕ) : w i l = (2 * w i (l+1)) % M i := by
  symm
  apply w_unique (Nat.mod_lt _ (M_pos _))
  apply ((Nat.mod_modEq _ _).mul_left _).trans
  rw [← mul_assoc,← show N (l+1) = N l * 2 from N_add l 1]
  exact w_mod _ _

theorem W_balanced (i l : ℕ) : 2 * |deltaW i l| < (M i:ℤ) := by
  have h := w_lt i (l+1)
  have h2 : (2 * w i (l+1)) / M i < 2 := Nat.div_lt_of_lt_mul (by omega)
  have ht := Nat.mod_add_div (2 * w i (l+1)) (M i)
  rw [← double_residue] at ht
  have ho := M_odd i
  have h1 := w_lt i l
  unfold deltaW
  have aux (n : ℕ) (hn : n < 2) : n = 0 ∨ n = 1 := by omega
  have hq := aux _ h2
  rcases hq with he|he <;>
    rw [he] at ht <;> simp only [mul_zero,mul_one] at ht <;>
    rw [abs_eq_max_neg] <;> omega

theorem exchange_unit {i : ℕ} (hi : 0 < i) (l : ℕ) :
    (N (l+1):ℤ) * deltaW i l - M i * deltaZ i l = 1 := by
  have h1 : (N l:ℤ) * w i l = M i * (z i l:ℤ) + 1 := by exact_mod_cast unit hi l
  have h2 : (N (l+1):ℤ) * w i (l+1) = M i * (z i (l+1):ℤ) + 1 := by
    exact_mod_cast unit hi (l+1)
  rw [deltaW,deltaZ]
  rw [show N (l+1) = N l * 2 from N_add l 1,Nat.cast_mul,Nat.cast_ofNat] at h2 ⊢
  linarith only [h1,h2]

theorem Z_balanced {i l : ℕ} (hi : 0 < i) (hl : 0 < l) :
    2 * |deltaZ i l| < (N (l+1):ℤ) := by
  have hh : 4 ≤ (N (l+1):ℤ) := by
    exact_mod_cast (show 4 ≤ N (l+1) from Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2 ≤ l+1))
  have hm : 0 < (M i:ℤ) := by exact_mod_cast M_pos i
  have e := exchange_unit hi l
  have h := W_balanced i l
  rw [abs_eq_max_neg] at h
  have hu : 2 * deltaW i l ≤ (M i:ℤ) - 1 := by omega
  have hv : -(2 * deltaW i l) ≤ (M i:ℤ) - 1 := by omega
  have hn : 0 ≤ (N (l+1):ℤ) := by omega
  have h₁ : 2 * deltaZ i l < (N (l+1):ℤ) := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith only [e,hh,mul_le_mul_of_nonneg_left hu hn]
  have h₂ : -(2 * deltaZ i l) < (N (l+1):ℤ) := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith only [e,hh,mul_le_mul_of_nonneg_left hv hn]
  rw [abs_eq_max_neg]
  omega

end Collatz.Rees
