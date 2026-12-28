module

public import Collatz.Basic.Shortcut
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! Executable single-row solver. All data and tests use natural numbers.
The accumulator at depth k is 2^(3k) times the remaining affine price. -/

@[expose] public section

namespace Collatz.Histories

open Function Finset

def traceClock : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x,0)
  | s+1, x => let p := traceClock s x
              (T p.1,p.2 + p.1%2)

/-- From the old scaled residual p, guess the start at depth k+1 and clock s. -/
def guess (k p s : ℕ) := 2^s * p / (3^(k+1) * 2^(3*k))

def price (k x s : ℕ) := 3^k*x*2^(3*k-s)

def bid (k y p s : ℕ) :=
  let x := guess k p s
  if x%2=1 ∧ traceClock s x = (y,k+1) then price (k+1) x s else 8*p

def trials (k y p : ℕ) :=
  insert (8*p) ((range (2*(k+1))).image fun a => bid k y p (k+1+a))

def nextRow (k y p : ℕ) :=
  (trials k y p).min' ⟨8*p,mem_insert_self _ _⟩

def row : ℕ → ℕ → ℕ
  | 0, y => y
  | k+1, y => nextRow k y (row k y)

/-- An equivalent integer comparison for the shorter-witness test. -/
def vetoTest (k x y s : ℕ) : Bool :=
  decide (row k y * 2^s ≤ (3^(k+1) * x)*2^(3*k))

theorem trace_spec (s x : ℕ) : traceClock s x = (T^[s] x,oddCount x s) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [traceClock,ih,iterate_succ_apply',oddCount]

theorem count_trials (n : ℕ) : ∑ k ∈ range n, 2*(k+1) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem trace_length_bound (n : ℕ) :
    (∑ k ∈ range n, ∑ a ∈ range (2*(k+1)), (k+1+a)) ≤ n*(n+1)*(3*n) := by
  rw [← count_trials n,sum_mul]
  apply sum_le_sum
  intro k hk
  calc
    _ ≤ ∑ _ ∈ range (2*(k+1)), 3*n := by
      apply sum_le_sum
      intro a ha
      have := mem_range.mp ha
      have := mem_range.mp hk
      omega
    _ = _ := by simp [sum_const,nsmul_eq_mul]

end Collatz.Histories
