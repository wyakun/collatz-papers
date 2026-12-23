module

public import Collatz.Reversal.Law
public import Collatz.SquareProfile.Independence

/-!
# Actual endpoint and survival probabilities at fixed excess
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

open SquareProfile
open SquareProfile.Condition

def restriction (q : ℝ) (c : Condition) (t h : ℕ) :=
  match c with
  | high => (1:ℝ)
  | safe => psi q (finish t h)

def slice (q : ℝ) (c : Condition) (d t h k : ℕ) :=
  if k < stop d t then mass q d k t h (event c) else 0

variable {q : ℝ} {d t h : ℕ}

theorem restriction_range (hq : Bias q) (c : Condition) (t h : ℕ) :
    0 ≤ restriction q c t h ∧ restriction q c t h ≤ 1 := by
  cases c with
  | high => exact ⟨zero_le_one,le_rfl⟩
  | safe => exact psi_bounds hq _

theorem slice_high (hd : 0 < d) (ht : bar t+(zeros d+h) ≤ t) (q : ℝ) :
    slice q high d t h =
      keptMass q d (zeros d) (Fluctuations.target (zeros d+h)) t := by
  funext k
  unfold slice keptMass
  split
  · rename_i hk
    have hf := (fitted hd (by omega : bar t+zeros d ≤ t) hk).1
    rw [event,high_mass hf ht q,free,Nat.sub_sub]
  rfl

theorem slice_safe (hd : 0 < d) (ht : bar t+(zeros d+h) ≤ t) (q : ℝ) :
    slice q safe d t h =
      passedMass q (finish t h) d (zeros d) (zeros d+h) t := by
  funext k
  unfold slice passedMass
  split
  · rename_i hk
    have hf := (fitted hd (by omega : bar t+zeros d ≤ t) hk).1
    rw [event,safe_mass hf ht q,free,Nat.sub_sub]
  rfl

/-- For fixed excess h, the profile holds with the absolute error
summed over all valuations. -/
theorem fixed_excess (hq : Bias q) (hl : q < slope) (hd : 0 < d)
    (c : Condition) (h : ℕ) :
    Tendsto (fun t => ∑' k, |slice q c d t h k -
      expected q d t k * restriction q c t h|) atTop (𝓝 0) := by
  cases c with
  | high =>
    apply (length_limit hq hl (target_fixed (zeros d+h)) hd (zeros d)).congr'
    filter_upwards [remains (zeros d+h)] with t ht
    simp only [slice_high hd ht,restriction,mul_one]
  | safe =>
    apply (moving hq hl hd (zeros d) (zeros d+h) (u := fun t => finish t h)
      (fun t => (finish_pos t h).le)).congr'
    filter_upwards [remains (zeros d+h)] with t ht
    rw [distanceSum,slice_safe hd ht]
    rfl

end

end Collatz.Reversal
