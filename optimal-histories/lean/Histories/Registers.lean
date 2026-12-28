module

public import Histories.Meter
public import Mathlib.Data.Nat.Size

/-! Bounds on every primitive output of the counted algorithm, including rejected prices and the value before division in each shortcut step. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma high_three (n : ℕ) : (countedThree n).high ≤ 3^n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [countedThree]
    dsimp only [Bind.bind,meterMonad,timesOp]
    rw [(counted_three n).1,pow_succ]
    exact max_le (ih.trans (by omega)) le_rfl

lemma high_clock (h : ∀ j ≤ s, (traceClock j x).1 ≤ m)
    (hs : s ≤ m) (hm : 1 ≤ m) : (countedClock s x).high ≤ 4*m := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have hp := ih (fun j hj => h j (by omega)) (by omega)
    have hu := h s (by omega)
    have hv : (traceClock s x).2 ≤ s := by rw [trace_spec]; exact oddCount_le _ _
    have hw := Nat.mul_le_mul (show 2*((traceClock s x).1%2)+1 ≤ 3 by omega) hu
    rw [countedClock]
    dsimp only [Bind.bind,Pure.pure,meterMonad,parityOp,timesOp,plusOp,divOp]
    rw [(counted_clock s x).1]
    simp only [max_le_iff]
    omega

lemma register_scale (hy : y%2=1) (n : ℕ) :
    6*n < 2^(6*n)*y :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ (by omega))

lemma high_carry (hy : y%2=1) (k : ℕ) : 8*row k y ≤ 2^(6*(k+1))*y := by
  apply (Nat.mul_le_mul_left 8 (row_size hy k)).trans
  rw [← mul_assoc,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma high_choice {a b m : ℕ} {p : Prop} [Decidable p]
    (ha : a ≤ m) (hb : b ≤ m) : (if p then a else b) ≤ m := by
  split <;> assumption

theorem high_bid (hy : y%2=1) (ha : a < 2*(k+1)) :
    (countedBid k y (row k y) a).high ≤ 4*(2^(6*(k+1))*y) := by
  let n := k+1
  let s := k+1+a
  let z := guess k (row k y) s
  let M := 2^(6*n)*y
  have hs : s < 3*(k+1) := by unfold s; omega
  have hM : 6*(k+1) < M := register_scale hy _
  have h5 : 2^(5*n)*y ≤ M :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h5' : 2^(5*n) ≤ M := (Nat.le_mul_of_pos_right _ (by omega)).trans h5
  have hc : 3^n ≤ M := (threes n).trans ((Nat.pow_le_pow_right (by decide)
    (show 2*n ≤ 5*n by omega)).trans h5')
  have h3 : (countedThree n).high ≤ M := (high_three n).trans hc
  have htop : 2^s*row k y ≤ M := (integer_sizes hy hs (Nat.zero_le s)).1
  have hd : 3^n*2^(3*k) ≤ M := (integer_sizes hy hs (Nat.zero_le s)).2.1.trans h5'
  have hu : ∀ j ≤ s, (traceClock j z).1 ≤ M := fun _ hj =>
    (integer_sizes hy hs hj).2.2.1
  have hz : z ≤ M := hu 0 (Nat.zero_le _)
  have ht := high_clock hu (by omega) (by omega)
  have hq : 3^n*z*2^(3*n-s) ≤ M :=
    (price_size (guess_size hy k s) hs.le).trans h5
  have hv : 3^n*z ≤ M := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq
  have hp := high_carry hy k
  dsimp only [countedBid,Bind.bind,meterMonad,plusOp,timesOp,shiftOp,divOp,minusOp,
    parityOp,selectOp]
  rw [(counted_three _).1,mul_comm (row k y)]
  have enlarge {v : ℕ} (h : v ≤ M) : v ≤ 4*M := by omega
  generalize hh : (countedThree (k+1)).high = u
  have hu' : u ≤ 4*M := by rw [← hh]; exact enlarge h3
  simp only [max_le_iff]
  repeat' first | apply And.intro | apply high_choice
  all_goals first | exact ht | exact hu' | exact enlarge htop | exact enlarge hd |
      exact enlarge hz | exact enlarge hq | exact enlarge hv | exact enlarge hp |
      dsimp only [M,n] at hM; omega

lemma high_sweep (hy : y%2=1) (hj : j ≤ 2*(k+1)) :
    (countedSweep k y (row k y) j).high ≤ 4*(2^(6*(k+1))*y) := by
  induction j with
  | zero =>
    change 8*row k y ≤ _
    exact (high_carry hy k).trans (by omega)
  | succ j ih =>
    have hc := high_bid hy (show j < 2*(k+1) from hj)
    have hr := ih (by omega)
    have hm := (integer_sizes hy (k := k) (s := k+1+j) (by omega) (Nat.zero_le _)).2.2.2.2
    have hu := hm.trans (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 5*(k+1) ≤ 6*(k+1) by omega)))
    rw [countedSweep]
    dsimp only [Bind.bind,meterMonad,minOp]
    rw [(counted_bid _ _ _ _).1]
    exact max_le hr (max_le hc ((min_le_right _ _).trans (hu.trans (by omega))))

lemma high_next (hy : y%2=1) (k : ℕ) :
    (countedNext k y (row k y)).high ≤ 4*(2^(6*(k+1))*y) := by
  have hM := register_scale hy (k+1)
  dsimp only [countedNext,Bind.bind,meterMonad,plusOp,timesOp]
  exact max_le (by omega) (max_le (by omega) (high_sweep hy le_rfl))

theorem high_row (hy : y%2=1) (n : ℕ) : (countedRow n y).high ≤ 4*(2^(6*n)*y) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countedRow]
    dsimp only [Bind.bind,meterMonad]
    rw [counted_correct]
    exact max_le (ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))))) (high_next hy k)

/-- The binary length of every primitive output, including all replays. -/
theorem counted_bits (hy : y%2=1) (n : ℕ) :
    (countedRow n y).high.size ≤ 6*n+2+y.size := by
  rw [Nat.size_le,pow_add,pow_add,mul_comm (2^(6*n)) (2^2),mul_assoc]
  exact lt_of_le_of_lt (high_row hy n)
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity))
      (by positivity))

theorem counted_solver (hy : y%2=1) (n : ℕ) :
    ((countedRow n y).out:ℝ) = 2^(3*n)*((y:ℝ)-table n y) ∧
    2*(countedRow n y).ops = 20*n^3+55*n^2+41*n ∧
    (countedRow n y).ops ≤ 58*n^3 ∧
    (countedRow n y).high.size ≤ 6*n+2+y.size :=
  ⟨by rw [counted_correct,row_exact hy],counted_exact n y,counted_cubic n y,counted_bits hy n⟩

end
end Collatz.Histories
