module

public import Collatz.Exchange.Decisions
public import Collatz.RunCost.Segment

/-!
# A logarithmic tail after the observation
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- Use a logarithmic tail even if the observation ends at a real
threshold. The next starting point is at this distance. -/
def length (r : ℕ) := r + 1 + Nat.log 2 (r+1)

lemma beyond (r : ℕ) : r < length r := by unfold length; omega

lemma positive (r : ℕ) : 0 < length r := Nat.zero_lt_of_lt (beyond r)

lemma length_bound (r : ℕ) : length r + 1 ≤ (r+2)^2 := by
  unfold length
  nlinarith [Nat.log_le_self 2 (r+1)]

lemma room {H r : ℕ} (hr : r < 2*H) : length r ≤ 3*H := by
  have hp : 2*H < 2^(H+1) := by
    rw [pow_succ,mul_comm _ 2]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self (by decide : 1 < 2)) (by decide))
  have hl := Nat.log_lt_of_lt_pow (by omega : r+1 ≠ 0) (show r+1 < 2^(H+1) by omega)
  unfold length
  omega

def fee (r : ℕ) := Real.log ((r:ℝ)+2)

lemma fee_pos (r : ℕ) : 0 < fee r := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])

theorem fee_length (r : ℕ) :
    log ((length r:ℝ)+1) ≤ 2*fee r := by
  have hn : ((length r:ℝ)+1) ≤ ((r:ℝ)+2)^2 := by exact_mod_cast length_bound r
  apply (log_le_log (by positivity) hn).trans_eq
  rw [log_pow,fee]
  norm_num

end

end Collatz.Watch
