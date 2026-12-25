module

public import Collatz.Opportunities.Local

/-!
# The auxiliary state after all remaining ranks have been used

Only the independent-letter comparison can run past the available ones.
The CRT convention gives zero in both coordinates in this state.
-/

@[expose] public section

namespace Collatz.Opportunities

open Rees Powers

noncomputable section

lemma zero_rank (l : ℕ) : deltaW 0 l = 0 ∧ deltaZ 0 l = 0 := by
  have hz (n : ℕ) : joint 0 n = 0 := by
    have h : joint 0 n % N n = 0 :=
      Eq.trans (Nat.chineseRemainder (coprime n 0) 0 1).property.1 (Nat.zero_mod _)
    have hl : joint 0 n < N n := by simpa [M] using joint_lt 0 n
    rwa [Nat.mod_eq_of_lt hl] at h
  simp [deltaW,deltaZ,w,z,hz]

/-- No future position in a window entered at rank zero can be marked. -/
theorem no_mark_zero (a b l : ℕ) (w z : Bits 30) : ¬ hasMark a b 0 l w z := by
  rintro ⟨k,_,_,_,_,hm⟩
  obtain ⟨hW,hZ⟩ := zero_rank (l+k)
  simp [markedAt,hW,hZ] at hm

end

end Collatz.Opportunities
