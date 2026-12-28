module
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Deterministic obstruction to a rational orbit of small height, §6.4.
A symbol denotes an entire aligned block, of multiplier A/B and
translation D(symbol)/B. The common denominator is prime to B. -/
@[expose] public section
namespace Crossings
abbrev Colour := Option Bool

structure Alphabet where
  A : ℕ
  B : ℕ
  D : Colour → ℤ
  base : 1 < B
  prime : Nat.Coprime B A
  distinguish : ∀ i j, (B : ℤ) ∣ D i - D j → i = j

namespace Alphabet
variable (P : Alphabet)

def Follows (w : ℕ → Colour) (q : ℤ) (y : ℕ → ℤ) (i : ℕ) : Prop :=
  (P.B : ℤ) * y (i+1) = (P.A : ℤ) * y i + q * P.D (w i)

theorem unique_next {w q y i j} (cop : IsCoprime (P.B : ℤ) q)
    (hi : P.Follows w q y i) (hj : P.Follows w q y j) (e : y i = y j) :
    w i = w j ∧ y (i+1) = y (j+1) := by
  unfold Follows at hi hj
  have h : q * (P.D (w i) - P.D (w j)) = (P.B : ℤ) * (y (i+1) - y (j+1)) := by
    rw [mul_sub, mul_sub, hi, hj, e]
    ring
  have s := P.distinguish (w i) (w j) (cop.dvd_of_dvd_mul_left ⟨_, h⟩)
  refine ⟨s, mul_left_cancel₀ (show (P.B : ℤ) ≠ 0 by have := P.base; omega) ?_⟩
  rw [hi, hj, s, e]

theorem equal_start {w q y i j L}
    (steps : ∀ r < L, P.Follows w q y (i+r) ∧ P.Follows w q y (j+r))
    (same : ∀ r < L, w (i+r) = w (j+r))
    (small : (y i - y j).natAbs < P.B ^ L) : y i = y j := by
  have iter (r : ℕ) (hr : r ≤ L) :
      (P.B : ℤ)^r * (y (i+r) - y (j+r)) = (P.A : ℤ)^r * (y i - y j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨hi, hj⟩ := steps r hr
      unfold Follows at hi hj
      rw [pow_succ, mul_assoc, ← Nat.add_assoc, ← Nat.add_assoc, mul_sub, hi, hj, same r hr]
      rw [add_sub_add_right_eq_sub, ← mul_sub, pow_succ', mul_assoc, ← ih (by omega)]
      ring
  have co : IsCoprime ((P.B : ℤ)^L) ((P.A : ℤ)^L) := by
    simpa using ((P.prime.pow_left L).pow_right L).isCoprime
  have h := co.dvd_of_dvd_mul_left (show (P.B : ℤ)^L ∣ (P.A : ℤ)^L * (y i - y j)
    from ⟨_, (iter L le_rfl).symm⟩)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using small))

/-- A matching prefix longer than the height budget forces agreement
up to the end of the common domain of the two shifted trajectories. -/
theorem continue_match {w q y i j L n} (cop : IsCoprime (P.B : ℤ) q)
    (steps : ∀ r ≤ n, P.Follows w q y (i+r) ∧ P.Follows w q y (j+r))
    (long : L ≤ n) (same : ∀ r < L, w (i+r) = w (j+r))
    (hi : 2 * (y i).natAbs < P.B ^ L) (hj : 2 * (y j).natAbs < P.B ^ L) :
    w (i+n) = w (j+n) := by
  have h := P.equal_start (fun r hr => steps r (le_trans (le_of_lt hr) long)) same
    (by have := Int.natAbs_sub_le (y i) (y j); omega)
  have eq (r : ℕ) (hr : r ≤ n) : y (i+r) = y (j+r) := by
    induction r with
    | zero => exact h
    | succ r ih =>
      obtain ⟨a,b⟩ := steps r (by omega)
      exact (P.unique_next cop a b (ih (by omega))).2
  exact (P.unique_next cop (steps n le_rfl).1 (steps n le_rfl).2 (eq n le_rfl)).1

/-- The periodic background has a constant rational orbit. -/
theorem fixed_background (w : ℕ → Colour) (i : ℕ) (h : w i = none) :
    P.Follows w ((P.B : ℤ) - P.A) (fun _ => P.D none) i := by
  unfold Follows
  rw [h]
  ring

theorem background_coprime : IsCoprime (P.B : ℤ) ((P.B : ℤ) - P.A) := by
  obtain ⟨u,v,h⟩ := P.prime.isCoprime
  refine ⟨u+v, -v, ?_⟩
  calc
    _ = u * (P.B : ℤ) + v * P.A := by ring
    _ = 1 := h
end Alphabet

/-- Complement the parent colour only in the third quarter. -/
def paint : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, i => if i%4 = 2 then !(paint n (i/4)) else paint n (i/4)

theorem paint_copy (k i j : ℕ) (e : paint k i = paint k j) (r t : ℕ) (ht : t < 4^r) :
    paint (k+r) (i*4^r+t) = paint (k+r) (j*4^r+t) := by
  induction r generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simpa [this] using e
  | succ r ih =>
    rw [pow_succ] at ht
    rw [Nat.add_succ, paint, paint, pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc j]
    rw [show (i*4^r*4+t)%4 = t%4 by omega, show (j*4^r*4+t)%4 = t%4 by omega,
      show (i*4^r*4+t)/4 = i*4^r+t/4 by omega,
      show (j*4^r*4+t)/4 = j*4^r+t/4 by omega, ih (t/4) (by omega)]

theorem paint_start (k r i : ℕ) : paint (k+r) (i*4^r) = paint k i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, paint, pow_succ, ← Nat.mul_assoc]
    simpa using ih

/-- Two equal quarters followed by a different symbol at the same offset. -/
theorem quarters (k r i : ℕ) :
    (∀ t < 4^r, paint (k+1+r) (4*i*4^r+t) =
      paint (k+1+r) ((4*i+1)*4^r+t)) ∧
    paint (k+1+r) ((4*i+1)*4^r) ≠ paint (k+1+r) ((4*i+2)*4^r) := by
  have a : paint (k+1) (4*i) = paint k i := by simp [paint]
  have b : paint (k+1) (4*i+1) = paint k i := by
    rw [paint, show (4*i+1)%4 = 1 by omega, show (4*i+1)/4 = i by omega]
    simp
  have c : paint (k+1) (4*i+2) = !(paint k i) := by
    rw [paint, show (4*i+2)%4 = 2 by omega, show (4*i+2)/4 = i by omega]
    simp
  refine ⟨paint_copy _ _ _ (a.trans b.symm) r, ?_⟩
  rw [paint_start, paint_start, b, c]
  cases paint k i <;> decide
end Crossings
