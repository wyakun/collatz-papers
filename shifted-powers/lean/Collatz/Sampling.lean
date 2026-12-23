module

public import Collatz.Local.Integer
public import Collatz.HigherProfile.Tests
public import Collatz.SquareProfile.Independence

@[expose] public section

namespace Collatz.Sampling

open Filter Topology Finset Classical Real
open Powers Rates SquareProfile SquareProfile.Condition HigherProfile

noncomputable section

variable {d t m : ℕ}

/-- Membership is tested by iterating the integer shortcut map. -/
def selected (d : ℕ) (c : Condition) (t : ℕ) :=
  (block t).filter fun m => Local.test c t (m^d - 1)

/-- The pair of statistics, expressed without parity words. -/
def values (d t m : ℕ) := (m.factorization 2, oddCount (m^d-1) t - bar t)

def cell (d : ℕ) (c : Condition) (t : ℕ) (z : ℕ × ℕ) :=
  (selected d c t).filter fun m => values d t m = z

lemma selected_iff (hd : 2 ≤ d) (ht : 0 < t) (hm : m ∈ block t) (c : Condition) :
    Local.test c t (m^d-1) ↔ event c (wordAt d t m) := by
  have h := (mem_Ico.mp hm).1
  cases c
  · exact actual_endpoint hd ht h
  · exact actual_survival hd ht h

theorem selected_size (hd : 2 ≤ d) (ht : 0 < t) (c : Condition) :
    probability d t (event c) = ((selected d c t).card:ℝ)/2^t := by
  rw [probability,eventCount,selected]
  congr 3
  exact filter_congr fun m hm => (selected_iff hd ht hm c).symm

theorem raw_cell (hd : 2 ≤ d) (ht : 0 < t) (c : Condition) (z : ℕ × ℕ) :
    raw d c t z = ((cell d c t z).card:ℝ)/2^t := by
  rw [raw,cell,selected,filter_filter,card_filter,layer]
  congr 2
  apply sum_congr rfl
  intro m hm
  have he := selected_iff hd ht hm c
  have hw : count (wordAt d t m) = oddCount (m^d-1) t := ones_bits _ le_rfl
  by_cases hp : event c (wordAt d t m)
  · have hb := (high_iff _).mp (event_high c ht _ hp)
    rw [hw] at hb
    have hs : oddCount (m^d-1) t - bar t = z.2 ↔ oddCount (m^d-1) t = bar t + z.2 := by
      omega
    simp [order,values,Prod.ext_iff,test,he,hp,hw,hs,ite_and]
  simp [test,he,hp]

theorem conditional_cell (hd : 2 ≤ d) (ht : 0 < t) (c : Condition) (z : ℕ × ℕ) :
    law d c t z = ((cell d c t z).card:ℝ) / (selected d c t).card := by
  rw [law,raw_cell hd ht,selected_size hd ht,div_div_div_cancel_right₀ (by positivity)]

theorem square_cell (ht : 0 < t) (c : Condition) (z : ℕ × ℕ) :
    conditioned c t z = ((cell 2 c t z).card:ℝ) / (selected 2 c t).card :=
  conditional_cell le_rfl ht c z

theorem square_raw_cell (ht : 0 < t) (c : Condition) (z : ℕ × ℕ) :
    array (t := t) (event c) z = ((cell 2 c t z).card:ℝ)/2^t :=
  raw_cell le_rfl ht c z

end

end Collatz.Sampling
