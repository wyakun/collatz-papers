module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# External input shared by the two separation arguments

Schlickewei's Subspace Theorem in dimension two at infinity, 2 and 3,
with forms X, X−Y at infinity and X,Y at both finite places. See
Y. F. Bilu, *Astérisque* 317 (2008), exposé 967, Theorem 2.3, p. 4,
https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5. The exponent is 1/r.

The four powers may be any divisors of the two nonzero coordinates.
Taking the full prime parts recovers the two finite-place factors.
Clearing the denominator and raising to r gives the integer inequality
below. A rational line is specified by a nonzero normal (a,−b).
We use only X Y (X−Y) ≠ 0, so both coefficients can be taken nonzero.

The external theorem has not been proved in this project. This file
only defines the input proposition. Every use takes an explicit proof
argument, and the finite lines and subsequent estimates are kept apart.
-/

@[expose] public section

namespace Collatz.Subspace

def height (X Y : ℤ) := max |X| |Y|

namespace External

def Schlickewei23 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ lines : Finset (ℤ × ℤ),
    ∀ X Y : ℤ, X ≠ 0 → Y ≠ 0 → X ≠ Y →
    ∀ i j k l : ℕ, (2:ℤ)^i ∣ X → (3:ℤ)^j ∣ X → (2:ℤ)^k ∣ Y → (3:ℤ)^l ∣ Y →
    (|X| * |X-Y|)^r * height X Y ≤ ((2:ℤ)^i * 3^j * 2^k * 3^l)^r →
    ∃ w ∈ lines, w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1*X = w.2*Y

end External

/-- A pair of positive powers of different bases, allowing exponent zero. -/
def Opposite (A B : ℤ) : Prop :=
  ∃ m n : ℕ, (A = (2:ℤ)^m ∧ B = (3:ℤ)^n) ∨ (A = (3:ℤ)^m ∧ B = (2:ℤ)^n)

variable {A B : ℤ}

lemma Opposite.pos (h : Opposite A B) : 0 < A ∧ 0 < B := by
  obtain ⟨m,n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> constructor <;> positivity

lemma Opposite.symm (h : Opposite A B) : Opposite B A := by
  obtain ⟨m,n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨n,m,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨n,m,Or.inl ⟨rfl,rfl⟩⟩

lemma Opposite.coprime (h : Opposite A B) : A.gcd B = 1 := by
  obtain ⟨m,n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · rw [← show ((2:ℕ):ℤ) = 2 by rfl,← show ((3:ℕ):ℤ) = 3 by rfl,
      ← Int.natCast_pow,← Int.natCast_pow,Int.gcd_natCast_natCast]
    exact ((by decide : Nat.Coprime 2 3).pow_left m).pow_right n
  rw [← show ((2:ℕ):ℤ) = 2 by rfl,← show ((3:ℕ):ℤ) = 3 by rfl,
    ← Int.natCast_pow,← Int.natCast_pow,Int.gcd_natCast_natCast]
  exact ((by decide : Nat.Coprime 3 2).pow_left m).pow_right n

end Collatz.Subspace
