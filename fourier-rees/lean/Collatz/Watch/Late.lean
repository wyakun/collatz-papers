module

public import Collatz.Watch.Charges

/-!
# The charge forced by a late carry
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

private lemma small_delta : δ < 1/18 := by norm_num [δ]

/-- A carry at position j forces a record of cost at least
one half of log(j+2), even when the last observation overruns. -/
theorem late {g : Grid} {H j : ℕ} {k : ℤ} (hs : Short g H)
    (hj : j+1 < H) (hk : g.carry k j ≠ 0) :
    log ((j:ℝ)+2) ≤ 2*charge g k H := by
  induction H using Nat.strong_induction_on generalizing g j with
  | ind H ih =>
    rcases lt_or_ge (cut g k H) (2*H) with hh|hh
    · set r := cut g k H
      rw [pay (r := r) rfl hh,mul_add]
      have he := fee_length r
      rcases lt_or_ge j (length r) with hl|hl
      · have hi : (j:ℝ)+2 ≤ (length r:ℝ)+1 := by exact_mod_cast (by omega : j+2 ≤ length r+1)
        exact (log_le_log (by positivity) hi).trans
          (he.trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (charge_nn _ _ _))))
      have hs' : Short (segment g (length r)) (H-length r) :=
        hs.segment (by omega)
      have hk' : (segment g (length r)).carry k (j-length r) ≠ 0 := by
        rwa [segment_carry,Nat.add_sub_of_le hl]
      have hx := ih _ (less hh) hs' (by omega : j-length r+1 < H-length r) hk'
      have ht : (j:ℝ)+2 ≤ ((length r:ℝ)+1)*(((j-length r:ℕ):ℝ)+2) := by
        rw [Nat.cast_sub hl]
        have hl' : (length r:ℝ) ≤ j := by exact_mod_cast hl
        nlinarith [Nat.cast_nonneg (α := ℝ) (length r)]
      apply (log_le_log (by positivity) ht).trans
      rw [log_mul (by positivity) (by positivity)]
      exact add_le_add he hx
    exact False.elim (hk ((hs.valid small_delta k).black _ hj
      (unfinished hh j (by omega)) (unfinished hh _ hj)))

end

end Collatz.Watch
