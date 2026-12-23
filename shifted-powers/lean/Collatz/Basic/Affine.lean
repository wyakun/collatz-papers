module

public import Collatz.Basic.Shortcut
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The affine expansion along a shortcut orbit

The offset is nonnegative and bounded uniformly over all parity words.
The resulting sign test compares an actual trajectory to its initial value.
-/

@[expose] public section

namespace Collatz

open Function

def offset (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if T^[j] x % 2 = 0 then offset x j else 3*offset x j + 2^j

lemma double_T_even {x : ℕ} (he : x%2 = 0) : 2*T x = x := by
  rw [T,ite_eq_left he]
  omega

lemma double_T_odd {x : ℕ} (ho : x%2 = 1) : 2*T x = 3*x+1 := by
  rw [T,ite_eq_right (by omega : x%2 ≠ 0)]
  omega

theorem affine (x j : ℕ) :
    2^j * T^[j] x = 3^(oddCount x j)*x + offset x j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [iterate_succ_apply',Nat.pow_succ,Nat.mul_assoc,offset,oddCount]
    by_cases he : T^[j] x%2 = 0
    · rw [double_T_even he,ite_eq_left he,he,Nat.add_zero,ih]
    have ho : T^[j] x%2 = 1 := by omega
    rw [double_T_odd ho,ite_eq_right he,ho,Nat.pow_succ]
    linarith only [ih]

lemma offset_bound (x j : ℕ) : offset x j + 2^j ≤ 3^j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [offset,Nat.pow_succ,Nat.pow_succ]
    split <;> omega

lemma offset_bound_mono (x : ℕ) {j t : ℕ} (h : j ≤ t) :
    offset x j + 2^t ≤ 3^t := by
  induction t, h using Nat.le_induction with
  | base => exact offset_bound x j
  | succ t _ ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem distinct_powers (s : ℕ) {j : ℕ} (hj : 0 < j) : 3^s ≠ (2:ℕ)^j := by
  have ho : 3^s%2 = 1 := by
    induction s with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ]; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.pow_succ]
  omega

/-- For sufficiently large starts, the slope alone gives both strict signs.
All prefixes of positive length up to the given horizon are covered. -/
theorem sign_test {x j t : ℕ} (hx : 3^t-2^t < x) (hj : 0 < j) (ht : j ≤ t) :
    (x < T^[j] x ↔ 2^j < 3^(oddCount x j)) ∧
    (T^[j] x < x ↔ 3^(oddCount x j) < 2^j) ∧ T^[j] x ≠ x := by
  have hb := offset_bound_mono x ht
  have hc : offset x j < x := by omega
  have he := affine x j
  have hp : 0 < 2^j := Nat.pow_pos (by decide)
  rcases lt_or_gt_of_ne (distinct_powers (oddCount x j) hj) with h|h
  · have hh : T^[j] x < x := by
      apply (Nat.mul_lt_mul_left hp).mp
      have h' := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h)
      linarith only [he,h',hc]
    omega
  have hh : x < T^[j] x := by
    apply (Nat.mul_lt_mul_left hp).mp
    have h' := Nat.mul_le_mul_right x (Nat.succ_le_of_lt h)
    linarith only [he,h',hc]
  omega

end Collatz
