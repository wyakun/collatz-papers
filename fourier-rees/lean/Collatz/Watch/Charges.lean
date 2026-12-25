module

public import Collatz.Watch.Stop

/-!
# A recursive charge for the observed part
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

lemma less {r H : ℕ} (h : r < 2*H) : H-length r < H := by
  have := positive r
  omega

/-- Each completed observation is charged only for its radius.
The final incomplete run has no cost. -/
def charge (g : Grid) (k : ℤ) (H : ℕ) : ℝ :=
  if _h : cut g k H < 2*H then
    fee (cut g k H) +
      charge (segment g (length (cut g k H))) k (H-length (cut g k H))
  else 0
termination_by H
decreasing_by exact less _h

variable {g : Grid} {k : ℤ} {H r : ℕ}

lemma pay (he : cut g k H = r) (hr : r < 2*H) :
    charge g k H = fee r + charge (segment g (length r)) k (H-length r) := by
  rw [charge,dite_eq_left (he.trans_lt hr),he]

lemma free (hc : 2*H ≤ cut g k H) : charge g k H = 0 := by
  rw [charge,dite_eq_right hc.not_gt]

theorem charge_nn (g : Grid) (k : ℤ) (H : ℕ) : 0 ≤ charge g k H := by
  induction H using Nat.strong_induction_on generalizing g with
  | ind H ih =>
    rcases lt_or_ge (cut g k H) (2*H) with h|h
    · rw [pay rfl h]
      exact add_nonneg (fee_pos _).le (ih _ (less h) _)
    exact (free h).symm.le

end

end Collatz.Watch
