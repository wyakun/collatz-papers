module

public import Histories.Boundary
public import Histories.EqualLength
public import Histories.CutoffCode

/-! Boundary examples for the cycle test, same-depth competition and shortest witnesses. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

/-- The strict detector can miss a cyclic endpoint. Even a true value
on the row of one is irrelevant to the test for an additional cycle. -/
theorem fixed_detection : ¬Detected 1 1 ∧ Detected 2 1 := by
  rw [← certificate_iff (by decide : 1%2=1),← certificate_iff (by decide : 1%2=1)]
  decide +kernel

/-- In the equal-depth example the losing word is a record at every
nonempty proper prefix. The final comparison against shorter paths
is verified separately in `loses_at_equal_length`. -/
theorem proper_prefix (hn : 0 < n) (hu : n < 12) : Win n 1366009 := by
  have h : Win 11 1366009 ∧ U^[11] 1366009 = 461551 := by
    apply (decoded_iff (k := 10) (by decide : 461551%2=1)).mp
    decide +kernel
  exact win_prefix_le h.1 hn (by omega)

/-- Equal energy at distinct lengths. No minimality is asserted here. -/
theorem shorter_tie :
    Witness 3 23 2 69 ∧ cost 3 23 = cost 2 69 ∧ U^[3] 23 = 5 ∧
    dur 3 23 = 7 ∧ dur 2 69 = 7 := by
  obtain ⟨hx,hs⟩ := (clock_exact (by decide : 23%2=1) (by decide : 5%2=1)
    (k := 3) (s := 7)).mp (by decide +kernel)
  obtain ⟨hz,ht⟩ := (clock_exact (by decide : 69%2=1) (by decide : 5%2=1)
    (k := 2) (s := 7)).mp (by decide +kernel)
  have h : cost 3 23 = cost 2 69 := by
    rw [energy_gain (by decide : 23%2=1),energy_gain (by decide : 69%2=1),hx,hz,
      gain,gain,hs,ht]
    norm_num
  exact ⟨⟨by decide,by decide,hz.trans hx.symm,h.le⟩,h,hx,hs,ht⟩

/-- The proposed clocks and the narrow interval both fit, but the
endpoints disagree. In fact the reference word sets a record. -/
theorem strip_alone :
    Win 4 31 ∧ dur 4 31 = 4 ∧ dur 1 209 = 2 ∧
    3^3*(31:ℝ)/2^2 - 209 = 1/4 ∧ U^[4] 31 = 161 ∧ U 209 = 157 ∧
    ¬Witness 4 31 1 209 ∧ ¬Vetoed 4 31 := by
  have hw : Win 4 31 := ones_win (by decide : 0 < 4)
  obtain ⟨hx,hs⟩ := (clock_exact (by decide : 31%2=1) (by decide : 161%2=1)
    (k := 4) (s := 4)).mp (by decide +kernel)
  obtain ⟨hz,ht⟩ := (clock_exact (by decide : 209%2=1) (by decide : 157%2=1)
    (k := 1) (s := 2)).mp (by decide +kernel)
  have hn : ¬Vetoed 4 31 := by
    rw [veto_iff hw.1 (by decide)]
    exact hw.signed_pos.not_ge
  exact ⟨hw,hs,ht,by norm_num,hx,hz,fun h => hn ⟨_,_,h⟩,hn⟩

end
end Collatz.Histories
