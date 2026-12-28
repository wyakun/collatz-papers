module

public import Histories.Opening
public import Histories.Tests

/-! The changes tested in Theorem 1.3 need not occur at the same depths. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma seven_before : least 3 = 7 := by
  have h₄ := least_mono (by decide : 0 < 3) (by decide : 3 ≤ 4)
  rw [fourth_least] at h₄
  have h := least_wins (by decide : 0 < 3)
  have ho := h.1
  have hg := least_gt (by decide : 0 < 3)
  apply le_antisymm h₄
  by_contra! hl
  have h' : U^[3] (least 3) = 1 := by
    rcases (show least 3 = 3 ∨ least 3 = 5 by omega) with he|he <;>
      rw [he] <;> decide +kernel
  exact hg.ne' (only_one h h')

lemma fifth_price : row 5 5 = 139968 := by decide +kernel

lemma fifth_nine : Win 5 9 ∧ U^[5] 9 = 5 := by
  apply (decoded_iff (k := 4) (by decide : 5%2=1)).mp
  rw [example_prices.2.1,fifth_price]
  decide +kernel

theorem fifth_least : least 5 = 9 := by
  have h₄ := least_mono (by decide : 0 < 4) (by decide : 4 ≤ 5)
  rw [fourth_least] at h₄
  apply le_antisymm (least_actual (by decide) fifth_nine.1)
  have h := least_wins (by decide : 0 < 5)
  have ho := h.1
  by_contra! hl
  have he : least 5 = 7 := by omega
  rw [he] at h
  have hu : U^[5] 7 = 1 := by
    rw [show 5=4+1 by rfl,iterate_succ_apply',win_seven.2]
    decide +kernel
  have := only_one h hu
  omega

theorem adjacent_peaks : largest 3 = 22/21 ∧ largest 5 = 28/27 := by
  constructor
  · have h := largest_bounds (by decide : 0 < 3)
    apply le_antisymm
    · rw [seven_before] at h
      norm_num at h
      exact h.2
    have hp := (largest_isGreatest (by decide : 0 < 3)).2
      (show factor 3 13 ∈ {a | ∃ y ∈ rows 3, 1 < y ∧ factor 3 y = a} from
        ⟨13,mem_rows.mpr (by decide),by decide,rfl⟩)
    rw [read_factor (by decide : 13%2 = 1) 2,example_prices.2.2.1,
      show row 2 13 = 792 by decide +kernel] at hp
    norm_num at hp
    exact hp
  apply le_antisymm ((largest_anti (by decide : 0 < 4) (by decide : 4 ≤ 5)).trans_eq
    fourth_largest)
  have hb := (largest_isGreatest (by decide : 0 < 5)).2
    (show factor 5 5 ∈ {a | ∃ y ∈ rows 5, 1 < y ∧ factor 5 y = a} from
      ⟨5,mem_rows.mpr (by decide),by decide,rfl⟩)
  rw [read_factor (by decide : 5%2 = 1) 4,example_prices.2.1,fifth_price] at hb
  norm_num at hb
  exact hb

theorem changes_apart :
    (least 3 = least 4 ∧ largest 4 < largest 3) ∧
    (least 4 < least 5 ∧ largest 4 = largest 5) := by
  rw [seven_before,fourth_least,fourth_largest,fifth_least,adjacent_peaks.1,adjacent_peaks.2]
  norm_num

end
end Collatz.Histories
