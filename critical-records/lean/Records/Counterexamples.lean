module

public import Records.Values

/-! Two distinct orders at a common endpoint, a veto at full depth, and a switch that destroys a record. All three checks use actual paths and the untruncated comparisons. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def FirstGain (n y : ℕ) (g p : ℝ) :=
  ∀ ⦃x k : ℕ⦄ ⦃f m : ℝ⦄, Path x y k f m → k ≤ n → f < g ∨ f = g ∧ m ≤ p

theorem record_only :
    Path 543 581 7 (2187/2048) (2347/2048) ∧
    Record 7 581 (2187/2048) (2347/2048) 0 ∧
    ¬FirstGain 7 581 (2187/2048) (2347/2048) := by
  refine ⟨?_,?_,?_⟩
  · exact exact_path 543 581 7 2187 2347 2048 [1,1,1,1,2,2,3] (by decide +kernel)
  · rw [Record,show 7-1=6 by rfl,H6_581,H7_581]; norm_num
  intro h
  have hc := h (exact_path 387 581 1 3 1 2 [1] (by decide +kernel)) (by decide)
  norm_num at hc

theorem gain_only :
    Path 51327 92495 10 (59049/32768) (68137/32768) ∧
    FirstGain 10 92495 (59049/32768) (68137/32768) ∧
    ¬Record 10 92495 (59049/32768) (68137/32768) 0 := by
  refine ⟨?_,?_,?_⟩
  · exact exact_path 51327 92495 10 59049 68137 32768
      [1,1,1,1,1,1,2,3,1,3] (by decide +kernel)
  · intro x k f m hp hk
    exact gain_first (g := 59049) (p := 68137) (q := 32768) (by decide)
      (by decide) (by decide +kernel) hp hk
  intro h
  have hc := h.2.1
  rw [show 10-1=9 by rfl,H9_92495] at hc
  norm_num at hc

theorem equal_depth :
    Path 1366009 461551 11 (177147/524288) (1254365/524288) ∧
    Record 11 461551 (177147/524288) (1254365/524288) 0 ∧
    Path 1366009 692327 12 (531441/1048576) (4287383/1048576) ∧
    Path 170751 692327 12 (531441/131072) (602353/131072) ∧
    table 11 692327 < 4287383/1048576 ∧
    4287383/1048576 < table 12 692327 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact exact_path 1366009 461551 11 177147 1254365 524288
      [2,1,2,1,2,1,4,2,1,1,2] (by decide +kernel)
  · rw [Record,show 11-1=10 by rfl,H10_461551,H11_461551]; norm_num
  · exact exact_path 1366009 692327 12 531441 4287383 1048576
      [2,1,2,1,2,1,4,2,1,1,2,1] (by decide +kernel)
  · exact exact_path 170751 692327 12 531441 602353 131072
      [1,1,1,1,1,1,1,2,3,1,1,3] (by decide +kernel)
  rw [H11_692327,H12_692327]
  norm_num

theorem switch :
    Path 33 29 3 (27/32) (37/32) ∧ Record 3 29 (27/32) (37/32) 0 ∧
    Path 61 53 3 (27/32) (49/32) ∧ ¬Record 3 53 (27/32) (49/32) 0 := by
  have hp : Path 61 53 3 (27/32) (49/32) :=
    exact_path 61 53 3 27 49 32 [3,1,1] (by decide +kernel)
  refine ⟨?_,?_,hp,?_⟩
  · exact exact_path 33 29 3 27 37 32 [2,2,1] (by decide +kernel)
  · rw [Record,show 3-1=2 by rfl,H2_29,H3_29]; norm_num
  intro h
  have hs : Path 61 23 1 (3/8) (1/8) := by
    simpa using exact_path 61 23 1 3 1 8 [3] (by decide +kernel)
  have hq : Path 23 53 2 (9/4) (5/4) := exact_path 23 53 2 9 5 4 [1,1] (by decide +kernel)
  have hw : Wins 53 (1+2) (3/8*(9/4)) (1/8*(9/4)+5/4) 0 := by
    norm_num
    exact (record_iff hp).mp h
  have hb := record_floor hs ((record_iff hs).mpr (Wins.prefix hq hw))
  norm_num at hb

end Examples

end
end Collatz.B2
