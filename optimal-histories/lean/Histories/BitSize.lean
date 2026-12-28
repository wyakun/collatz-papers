module

public import Histories.Solver

/-! Bit sizes for the integer recursion, including candidates rejected by replay. No restriction on the size of a positive odd endpoint. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma row_size (hy : y%2 = 1) (n : ℕ) : row n y ≤ 2^(3*n)*y := by
  rw [← Nat.cast_le (α := ℝ),row_exact hy]
  push_cast
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (table_nn _ _)) (by positivity)

lemma guess_size (hy : y%2 = 1) (k s : ℕ) :
    guess k (row k y) s ≤ 2^s*y := by
  have ha := Nat.div_mul_le_self (2^s*row k y) (3^(k+1)*2^(3*k))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (3:ℕ)^(k+1)*2^(3*k))).mp
  refine (ha.trans (Nat.mul_le_mul_left _ (row_size hy k))).trans ?_
  rw [mul_assoc (2^s) y]
  apply Nat.mul_le_mul_left (2^s)
  rw [mul_comm (2^(3*k))]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))

lemma trace_bound (x j : ℕ) : T^[j] x ≤ 2^j*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    have h : T (T^[j] x) ≤ 2*T^[j] x := by
      generalize T^[j] x = u
      unfold T
      split <;> omega
    omega

lemma threes (n : ℕ) : 3^n ≤ 2^(2*n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _

lemma price_size (hx : x ≤ 2^s*y) (hs : s ≤ 3*n) : price n x s ≤ 2^(5*n)*y := by
  have h := Nat.mul_le_mul_right (2^(3*n-s)) (Nat.mul_le_mul (threes n) hx)
  apply h.trans
  rw [show 5*n=2*n+s+(3*n-s) by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem integer_sizes (hy : y%2 = 1) (hs : s < 3*(k+1)) (hj : j ≤ s) :
    2^s * row k y ≤ 2^(6*(k+1))*y ∧ 3^(k+1)*2^(3*k) ≤ 2^(5*(k+1)) ∧
    (traceClock j (guess k (row k y) s)).1 ≤ 2^(6*(k+1))*y ∧
    (traceClock j (guess k (row k y) s)).2 ≤ j ∧
    bid k y (row k y) s ≤ 2^(5*(k+1))*y := by
  rw [trace_spec]
  refine ⟨?_,?_,?_,oddCount_le _ _,?_⟩
  · apply (Nat.mul_le_mul_left (2^s) (row_size hy k)).trans
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · apply (Nat.mul_le_mul_right _ (threes (k+1))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (trace_bound _ _).trans
    apply (Nat.mul_le_mul_left (2^j) (guess_size hy _ _)).trans
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [bid]
  split
  · exact price_size (guess_size hy k s) hs.le
  apply (Nat.mul_le_mul_left 8 (row_size hy _)).trans
  rw [← mul_assoc,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end
end Collatz.Histories
