module

public import Histories.FixedBlock
public import Histories.FourthRows
public import Histories.ExactBlocks

/-! The comparison of the two different extremal starts and their common finite block at depth four. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma label_seven : 7 ∈ labels 4 :=
  mem_labels.mpr ⟨win_seven.1,by rw [win_seven.2]; decide⟩

lemma label_nine : 9 ∈ labels 4 :=
  mem_labels.mpr ⟨win_nine.1,by rw [win_nine.2]; decide⟩

lemma opening_group : 9 ∈ group 4 7 :=
  mem_filter.mpr ⟨label_nine,.single ⟨label_seven,label_nine,0,by decide,1,by decide,
    by decide +kernel⟩⟩

theorem opening_blocks :
    seen 4 1 = (1,1) ∧ seen 4 7 = (7,0) ∧ seen 4 9 = (7,0) := by
  have hu := unresolved (n := 4) (by decide : 7 ≠ 1)
    ⟨5,0,by rw [show 5 = 4+1 by rfl,iterate_succ_apply',win_seven.2]; decide +kernel⟩
  have he : minOrZero (group 4 7) = 7 := by
    refine minOrZero_eq (group_self label_seven) ?_
    intro z hz
    have hne := mt (same_fixed hz).mp (by decide : 7 ≠ 1)
    have h := least_le (mem_erase.mpr ⟨hne,(mem_filter.mp hz).1⟩ : z ∈ other 4)
    rwa [fourth_least] at h
  have hg := connected opening_group
  have hl : lengths 4 7 = lengths 4 9 := by simp only [lengths,hg]
  rw [seen_one (by decide : 0 < 4),seen,seen,← hg,← hl,hu,he]
  simp [minOrZero]

end
end Collatz.Histories
