module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Basic

/-!
# The shortcut map and its two input counts

We extend the map to zero. Each count records inputs before the corresponding
step, so the state at the right endpoint is excluded.
-/

@[expose] public section

namespace Collatz

open Function

/-- One shortcut step. -/
def T (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3*x+1) / 2

@[simp] theorem T_even (m : ℕ) : T (2*m) = m := by
  unfold T
  split <;> omega

@[simp] theorem T_odd (m : ℕ) : T (2*m+1) = 3*m+2 := by
  unfold T
  split <;> omega

@[simp] theorem T_zero : T 0 = 0 := rfl
@[simp] theorem T_one : T 1 = 2 := rfl
@[simp] theorem T_two : T 2 = 1 := rfl

theorem T_pos {x : ℕ} (h : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

theorem T_iterate_pos {x : ℕ} (h : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact T_pos ih

theorem T_lower (x : ℕ) : x ≤ 2 * T x := by
  unfold T
  split <;> omega

/-- Eventual arrival, including time zero. -/
def Hits (x y : ℕ) : Prop := ∃ t : ℕ, T^[t] x = y

/-- Number of odd inputs in the first h steps. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => oddCount x h + T^[h] x % 2

/-- Number of even inputs in the same segment. -/
def evenCount (x h : ℕ) := h - oddCount x h

@[simp] theorem oddCount_zero (x : ℕ) : oddCount x 0 = 0 := rfl
@[simp] theorem evenCount_zero (x : ℕ) : evenCount x 0 = 0 := rfl

lemma oddCount_le (x h : ℕ) : oddCount x h ≤ h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => rw [oddCount]; omega

lemma counts_add (x h : ℕ) : evenCount x h + oddCount x h = h :=
  Nat.sub_add_cancel (oddCount_le x h)

lemma count_even_step {x h : ℕ} (he : T^[h] x % 2 = 0) :
    oddCount x (h+1) = oddCount x h ∧ evenCount x (h+1) = evenCount x h + 1 := by
  have := oddCount_le x h
  unfold evenCount
  rw [oddCount, he]
  omega

lemma count_odd_step {x h : ℕ} (ho : T^[h] x % 2 = 1) :
    oddCount x (h+1) = oddCount x h + 1 ∧ evenCount x (h+1) = evenCount x h := by
  unfold evenCount
  rw [oddCount,ho]
  omega

/-- Counts on successive segments add, with the second starting at the first endpoint. -/
theorem oddCount_add (x h r : ℕ) :
    oddCount x (h+r) = oddCount x h + oddCount (T^[h] x) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount,ih]
    rw [Nat.add_comm h r, iterate_add_apply]
    omega

theorem evenCount_add (x h r : ℕ) :
    evenCount x (h+r) = evenCount x h + evenCount (T^[h] x) r := by
  have := oddCount_add x h r
  have h₁ := counts_add x h
  have h₂ := counts_add (T^[h] x) r
  have h₃ := counts_add x (h+r)
  omega

end Collatz
