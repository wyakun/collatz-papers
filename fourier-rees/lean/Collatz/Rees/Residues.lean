module

public import Collatz.Basic.Parity
public import Mathlib.Tactic.Positivity

/-!
# The paired binary and ternary digits

We compute both modular inverses by a single Chinese remainder.
The exact integral identity fixes their signs and representatives,
including the case of a final block of length zero.
-/

@[expose] public section

namespace Collatz.Rees

abbrev N (L : ℕ) := (2 : ℕ)^L
abbrev M (i : ℕ) := (3 : ℕ)^i

theorem coprime (L i : ℕ) : (N L).Coprime (M i) :=
  ((by decide : Nat.Coprime 2 3).pow_left L).pow_right i

lemma N_pos (L : ℕ) : 0 < N L := Nat.pow_pos (by decide)
lemma M_pos (i : ℕ) : 0 < M i := Nat.pow_pos (by decide)

lemma M_odd (i : ℕ) : M i % 2 = 1 := by
  simp [M,Nat.pow_mod]

lemma M_gt {i : ℕ} (hi : 0 < i) : 1 < M i := by
  exact Nat.one_lt_pow (by omega) (by decide)

def joint (i L : ℕ) := (Nat.chineseRemainder (coprime L i) 0 1).val

/-- Least nonnegative residue of −3⁻ⁱ modulo 2^L. -/
def z (i L : ℕ) := joint i L / M i

/-- Least nonnegative residue of 2⁻ᴸ modulo 3^i. -/
def w (i L : ℕ) := joint i L / N L

theorem joint_lt (i L : ℕ) : joint i L < N L * M i :=
  Nat.chineseRemainder_lt_mul _ _ _ (N_pos _).ne' (M_pos _).ne'

theorem z_lt (i L : ℕ) : z i L < N L :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact joint_lt _ _)

theorem w_lt (i L : ℕ) : w i L < M i := Nat.div_lt_of_lt_mul (joint_lt _ _)

theorem unit {i : ℕ} (hi : 0 < i) (L : ℕ) :
    N L * w i L = M i * z i L + 1 := by
  have h0 : joint i L % N L = 0 := by
    have h := (Nat.chineseRemainder (coprime L i) 0 1).property.1
    exact Eq.trans h (Nat.zero_mod _)
  have h1 : joint i L % M i = 1 :=
    Eq.trans (Nat.chineseRemainder (coprime L i) 0 1).property.2
      (Nat.mod_eq_of_lt (M_gt hi))
  have ha := Nat.mod_add_div (joint i L) (N L)
  have hb := Nat.mod_add_div (joint i L) (M i)
  rw [h0] at ha
  rw [h1] at hb
  unfold w z
  omega

theorem w_mod (i L : ℕ) : N L * w i L ≡ 1 [MOD M i] := by
  by_cases hi : 0 < i
  · rw [unit hi]
    simp [Nat.ModEq]
  rw [show i = 0 by omega]
  exact Nat.modEq_one

theorem z_mod {i : ℕ} (hi : 0 < i) (L : ℕ) : M i * z i L + 1 ≡ 0 [MOD N L] := by
  rw [← unit hi]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

theorem w_unique {i L a : ℕ} (ha : a < M i) (he : N L * a ≡ 1 [MOD M i]) :
    a = w i L :=
  (Nat.ModEq.cancel_left_of_coprime (coprime L i).symm
    (he.trans (w_mod _ _).symm)).eq_of_lt_of_lt ha (w_lt _ _)

theorem z_unique {i L a : ℕ} (hi : 0 < i) (ha : a < N L)
    (he : M i * a + 1 ≡ 0 [MOD N L]) : a = z i L :=
  (Nat.ModEq.cancel_left_of_coprime (coprime L i)
    ((he.trans (z_mod hi _).symm).add_right_cancel' 1)).eq_of_lt_of_lt ha (z_lt _ _)

end Collatz.Rees
