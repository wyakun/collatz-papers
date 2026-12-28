module

public import Histories.Changes

/-! Independent kernel calculation for the counterexample to the converse of the shorter test for an individual start. The data are from Example 2.5 of Digit Laws. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma equal_prices :
    row 11 692327 = 5947009975222272 ∧ row 12 692327 = 47576033363755008 := by
  decide +kernel

theorem loses_at_equal_length :
    Admissible 1366009 ∧ U^[12] 1366009 = 692327 ∧ 0 < signed 12 1366009 ∧
      ¬Win 12 1366009 ∧ Win 12 170751 ∧ U^[12] 170751 = 692327 := by
  have hx : 1366009%2=1 := by decide
  have hy : 692327%2=1 := by decide
  obtain ⟨he,hs⟩ := (clock_exact hx hy (s := 20) (k := 12)).mp (by decide +kernel)
  have hw : Win 12 170751 ∧ U^[12] 170751 = 692327 := by
    apply (decoded_iff (k := 11) hy).mp
    rw [equal_prices.1,equal_prices.2]
    decide +kernel
  have hp : 0 < signed 12 1366009 := by
    apply lt_of_not_ge
    rw [← veto_iff hx (by decide),← veto_exact hx 11,he,hs,vetoTest,equal_prices.1]
    decide +kernel
  refine ⟨⟨hx,by decide,by decide +kernel⟩,he,hp,?_,hw⟩
  intro h
  exact (by decide : 1366009 ≠ 170751) (row_unique h hw.1 (he.trans hw.2.symm))

end
end Collatz.Histories
