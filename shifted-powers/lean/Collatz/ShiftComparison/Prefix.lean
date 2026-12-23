module

public import Collatz.FixedPrefix.Odds
public import Collatz.HigherProfile.Tests

/-!
# Endpoint thresholds for coupled suffixes on an even layer
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d k t j : ℕ}

lemma forced_count (hk : 0 < k) (w : Bits (free d k t)) (hj : j ≤ d*k+zeros d)
    (ht : j ≤ t) :
    ones (Second.pattern d k t w) j =
      min j (d*k) - 1 + if d*k+1 < j then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ones_succ _ ht,ih (by omega) (by omega)]
    have he : Second.pattern d k t w ⟨j,ht⟩ =
        decide ((0 < j ∧ j < d*k) ∨ j = d*k+1) := by
      simp [Second.pattern,Second.forced,hk.ne',show j < d*k+zeros d by omega]
    rw [he]
    by_cases hp : (0 < j ∧ j < d*k) ∨ j = d*k+1
    · rw [decide_eq_true hp,Bool.toNat_true]
      split_ifs <;> omega
    rw [decide_eq_false hp,Bool.toNat_false]
    split_ifs <;> omega

lemma fixed_ones (hd : 0 < d) (hk : 0 < k) :
    count (before d k) + d%2 = d*k := by
  let n := d*k + zeros d
  let w : Bits (free d k n) := fun _ => false
  have hf : d*k+zeros d+free d k n = n := Nat.add_sub_of_le le_rfl
  have hc := forced_count hk w (show n ≤ d*k+zeros d from le_rfl) le_rfl
  change count (Second.pattern d k n w) = _ at hc
  rw [glued hf w,count_cast hf,count_append,show count w = 0 by
    exact Nat.eq_zero_of_le_zero ((count_le w).trans (by simp [Powers.free,n]))] at hc
  have hp := Nat.mul_pos hd hk
  unfold n at hc
  by_cases ho : d%2 = 1
  · have hz := zeros_odd ho
    split_ifs at hc <;> omega
  have hz : 2 ≤ zeros d := by rw [zeros_even (by omega : d%2 = 0)]; omega
  split_ifs at hc <;> omega

theorem complete (hd : 0 < d) (hk : 0 < k) (ht : d*k + zeros d ≤ t)
    (w : Bits (free d k t)) :
    count (Second.pattern d k t w) + d%2 = count (pattern d k t w) := by
  have hf : d*k+zeros d+free d k t = t := Nat.add_sub_of_le ht
  rw [glued hf w,count_cast hf,count_append,count_pattern hf]
  have := fixed_ones hd hk
  omega

def hitAt (t j : ℕ) (w : Bits t) : ℕ := if bar t + j ≤ count w then 1 else 0

theorem same_test (hd : 0 < d) (ht : bar t + zeros d + 1 ≤ t) (hk : 0 < k)
    (w : Bits (free d k t)) :
    hitAt t 0 (Second.pattern d k t w) = hitAt t (d%2) (pattern d k t w) := by
  by_cases hf : d*k + zeros d ≤ t
  · rw [hitAt,hitAt,← complete hd hk hf w]
    simp
  have hc := forced_count hk w (lt_of_not_ge hf).le (le_refl t)
  rw [hitAt,hitAt,count,count,hc,prefix_pattern w le_rfl]
  split_ifs <;> omega

end

end Collatz.ShiftComparison
