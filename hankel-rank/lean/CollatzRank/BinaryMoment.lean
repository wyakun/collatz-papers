module

public import CollatzRank.SampleData
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The two-adic lift of a finite shortcut word and an exponential moment
over all residue classes, including zero. -/

@[expose] public section
namespace CollatzRank
open Finset

theorem oddCount_add (x : ℤ) (i j : ℕ) :
    oddCount x (i+j) = oddCount x i + oddCount (orbit x i) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, ih, orbit_add, oddCount]
    split <;> omega

/-- Shift an input by 2^k times any integer. -/
theorem binary_shift (x a : ℤ) (k : ℕ) :
    let y := x + 2^k*a
    oddCount y k = oddCount x k ∧
    orbit y k = orbit x k + 3^oddCount x k*a := by
  induction k generalizing x a with
  | zero => simp [oddCount, orbit]
  | succ k ih =>
    dsimp only
    set y := x + 2^(k+1)*a with hy
    have hy' : y = x + 2*(2^k*a) := by rw [hy, pow_succ]; ring
    have hpar : y % 2 = x % 2 := by rw [hy', Int.add_mul_emod_self_left]
    rw [Nat.add_comm k 1, oddCount_add y, oddCount_add x,
      orbit_add y, orbit_add x]
    by_cases h : x % 2 = 0
    · have hstep : orbit y 1 = orbit x 1 + 2^k*a := by
        simp only [orbit, hpar, ite_eq_left h]
        omega
      have hy₁ : oddCount y 1 = 0 := by simp [oddCount, orbit, hpar, h]
      have hx₁ : oddCount x 1 = 0 := by simp [oddCount, orbit, h]
      rw [hstep, hy₁, hx₁, zero_add, zero_add]
      exact ih (orbit x 1) a
    · have hstep : orbit y 1 = orbit x 1 + 2^k*(3*a) := by
        simp only [orbit, hpar, ite_eq_right h]
        rw [show 2^k*(3*a) = 3*(2^k*a) by ring]
        omega
      have hy₁ : oddCount y 1 = 1 := by simp [oddCount, orbit, hpar, h]
      have hx₁ : oddCount x 1 = 1 := by simp [oddCount, orbit, h]
      have ha := ih (orbit x 1) (3*a)
      dsimp only at ha
      rw [hstep, hy₁, hx₁, ha.1, ha.2, pow_add]
      constructor
      · rfl
      · ring

theorem binary_remainder_bounds {x : ℤ} {k : ℕ} (hx : 0 ≤ x) (hk : x < 2^k) :
    0 ≤ orbit x k ∧ orbit x k < 3^oddCount x k := by
  have nonneg (z : ℤ) (hz : 0 ≤ z) (i : ℕ) : 0 ≤ orbit z i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [orbit]; split <;> omega
  have neg (z : ℤ) (hz : z < 0) (i : ℕ) : orbit z i < 0 := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [orbit]; split <;> omega
  have hn := neg (x+2^k*(-1)) (by omega) k
  rw [(binary_shift x (-1) k).2] at hn
  exact ⟨nonneg x hx k, by omega⟩

private lemma power3_odd (n : ℕ) : (3:ℤ)^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; decide

/-- Sum over every positive and zero representative, each used once. -/
theorem odd_count_moment (k : ℕ) :
    (∑ j ∈ range (2^k), (2:ℝ)^oddCount j k) = 3^k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib, pow_succ,
      ← ih, Finset.sum_mul]
    refine sum_congr rfl ?_
    intro i _
    have hs := binary_shift i 1 k
    dsimp only at hs
    simp only [mul_one] at hs
    have hp : orbit ((i:ℤ) + 2^k) k % 2 ≠ orbit i k % 2 := by
      rw [hs.2]
      have := power3_odd (oddCount i k)
      omega
    have he : (↑((2:ℕ)^k+i):ℤ) = (i:ℤ)+2^k := by push_cast; ring
    rw [he, oddCount, oddCount, hs.1]
    split_ifs <;> first | omega | (rw [pow_succ]; ring)

end CollatzRank
