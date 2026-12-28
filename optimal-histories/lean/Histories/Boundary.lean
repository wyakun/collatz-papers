module

public import Histories.Changes
public import Histories.Witness

/-! Fixed-row prices, boundary cases for short comparisons, and all numerical data of Example 7.2. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma fixed_duration (n : ℕ) : dur n 1 = 2*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [dur_succ,fixed,ih,show exponent 1 = 2 by decide +kernel]; omega

theorem fixed_price (n : ℕ) : row n 1 = 6^n := by
  rcases n.eq_zero_or_pos with hn|hn
  · subst n; rfl
  rw [winner_row (win_one hn) (fixed n),price,fixed_duration,show 3*n-2*n=n by omega,
    mul_one,← mul_pow]
  rfl

theorem fixed_factor (hn : 0 < n) : factor n 1 = 4/3 := by
  rw [factor_eq (by decide : 1%2=1),inc_one hn,toll_one,exp_log (by norm_num)]

theorem opening_paths :
    (List.range 5).map (fun i => U^[i] 7) = [7,11,17,13,5] ∧
    (List.range 5).map (fun i => U^[i] 9) = [9,7,11,17,13] ∧
    U^[5] 7 = 1 ∧ U^[6] 9 = 1 := by decide +kernel

theorem opening_extra :
    row 2 13 = 792 ∧ factor 3 13 = 22/21 ∧ factor 5 5 = 28/27 := by
  have h : row 2 13 = 792 := by decide +kernel
  rw [read_factor (by decide : 13%2=1) 2,read_factor (by decide : 5%2=1) 4,
    h,example_prices.2.2.1,example_prices.2.1,fifth_price]
  norm_num

theorem direct_exclusion (hx : x%2=1) (hg : 1 < x) (hu : U x = 1) (hn : 0 < n) :
    signed n x = toll x ∧ 0 < signed n x ∧ ¬Win n x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he : U^[a+1] x = 1 := by rw [iterate_succ_apply,hu,fixed]
  have h : signed (a+1) x = toll x := by
    rw [signed,cost_cons,hu,he,cost_one,Nat.add_sub_cancel,value_one,add_sub_cancel_right]
  exact ⟨h,h.symm ▸ toll_pos hx,fun hw => hg.ne' (only_one hw he)⟩

theorem shortest_positive (hx : x%2=1) (h : Witness n x k z) : 0 < k := by
  by_contra! hk
  have ha := h.2.2.2
  rw [Nat.eq_zero_of_le_zero hk,cost_zero] at ha
  exact (cost_pos hx ((Nat.zero_le _).trans_lt h.1)).not_ge ha

end
end Collatz.Histories
