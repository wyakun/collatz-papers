module

public import Histories.Readout

/-! The two active rows used in the opening example. Only small natural-number reductions are needed. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

theorem example_prices :
    row 3 5 = 2304 ∧ row 4 5 = 18144 ∧ row 3 13 = 6048 ∧ row 4 13 = 46656 := by
  decide +kernel

lemma win_seven : Win 4 7 ∧ U^[4] 7 = 5 := by
  apply (decoded_iff (k := 3) (by decide : 5%2 = 1)).mp
  rw [example_prices.1,example_prices.2.1]
  decide +kernel

lemma win_nine : Win 4 9 ∧ U^[4] 9 = 13 := by
  apply (decoded_iff (k := 3) (by decide : 13%2 = 1)).mp
  rw [example_prices.2.2.1,example_prices.2.2.2]
  decide +kernel

theorem example_values :
    factor 4 5 = 64/63 ∧ factor 4 13 = 28/27 := by
  rw [read_factor (by decide : 5%2=1) 3,read_factor (by decide : 13%2=1) 3,
    example_prices.1,example_prices.2.1,example_prices.2.2.1,example_prices.2.2.2]
  norm_num

theorem fourth_least : least 4 = 7 := by
  apply le_antisymm (least_actual (by decide) win_seven.1)
  have h := least_wins (by decide : 0 < 4)
  have ho := h.1
  have hg := least_gt (by decide : 0 < 4)
  by_contra! hl
  have h' : U^[4] (least 4) = 1 := by
    rcases (show least 4 = 3 ∨ least 4 = 5 by omega) with he|he <;>
      rw [he] <;> decide +kernel
  exact hg.ne' (only_one h h')

theorem fourth_largest : largest 4 = 28/27 := by
  have hn : 0 < 4 := by decide
  apply le_antisymm
  · have h := peak_wins hn
    have h₁ := least_actual (peak_gt hn) h
    rw [fourth_least] at h₁
    have ho := h.1
    rw [largest,peak]
    by_cases he : peakLabel 4 = 7
    · rw [he,win_seven.1.score_eq,win_seven.2,
        ← factor_eq (by decide : 5%2=1),example_values.1]
      norm_num
    have ht := (score_le 4 (peakLabel 4)).trans (toll_anti
      (by decide : 0 < 9) (by omega))
    refine (exp_le_exp.mpr ht).trans ?_
    rw [toll,exp_log (by positivity)]
    norm_num
  rw [← example_values.2]
  exact (largest_isGreatest hn).2 ⟨13,mem_rows.mpr (by decide),by decide,rfl⟩

end
end Collatz.Histories
