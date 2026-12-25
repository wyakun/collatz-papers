module

public import Collatz.Watch.Iteration

/-!
# The remaining first-observation estimate
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- A single observation, grouped by its radius. No code or
quantity involving later observations occurs in this definition. -/
def oneScale (β : ℝ) (H i : ℕ) (k : ℤ) (g : Grid) :=
  if cut g k H < 2*H ∧ Nat.log 2 (cut g k H+1) = i then
    exp (-β*seen g k (length (cut g k H))) else 0

def Decay (p β b C : ℝ) :=
  ∀ H n : ℕ, 6*H ≤ n → ∀ u e k i,
    E p (fun x : Bits n => oneScale β H i k (grid u e x)) ≤ C*exp (-b*i)

/-- First observation estimate for the right reading direction.
The starting numerators include all initial inverse powers and
frequencies. The independent word need not be admissible. -/
def Observation : Prop :=
  ∀ d β : ℝ, 0 < d → 0 < β →
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ, d ≤ p → p ≤ 1-d → Decay p β b C

lemma fee_bound (r : ℕ) :
    fee r ≤ ((Nat.log 2 (r+1):ℕ):ℝ)+1 := by
  have h : r+2 ≤ 2^(Nat.log 2 (r+1)+1) := Nat.lt_pow_succ_log_self (by decide) (r+1)
  have h' : (r:ℝ)+2 ≤ 2^(Nat.log 2 (r+1)+1) := by exact_mod_cast h
  apply (log_le_log (by positivity) h').trans
  rw [log_pow,Nat.cast_succ]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

def rate (b : ℝ) (i : ℕ) := exp (b/2*((i:ℝ)+1))

lemma oneScale_nn (β : ℝ) (H i : ℕ) (k : ℤ) (g : Grid) :
    0 ≤ oneScale β H i k g := by
  unfold oneScale
  split <;> positivity

end

end Collatz.Watch
