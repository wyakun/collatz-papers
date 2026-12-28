module

public import Histories.Labels

/-! The fixed row and a uniform comparison at all other endpoints. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

@[simp] theorem fixed (n : ℕ) : U^[n] 1 = 1 := iterate_fixed U_one n

lemma toll_one : toll 1 = log (4/3) := by norm_num [toll]

lemma cost_bound (hx : x%2 = 1) (n : ℕ) : cost n x ≤ n * toll 1 := by
  have h : cost n x ≤ ∑ _ ∈ range n, toll 1 :=
    sum_le_sum fun i _ => toll_anti one_pos (nat_pos (odd_iter hx i))
  simpa using h

@[simp] lemma cost_one (n : ℕ) : cost n 1 = n * toll 1 := by simp [cost]

@[simp] theorem value_one (n : ℕ) : value n 1 = n * toll 1 := by
  apply le_antisymm
  · obtain ⟨x,k,hx,hk,_,h⟩ := value_best (by decide : 1%2 = 1) n
    rw [← h]
    exact (cost_bound hx k).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) (toll_nn 1))
  simpa using cost_le (by decide : 1%2=1) (le_refl n)

theorem inc_one (hn : 0 < n) : inc n 1 = toll 1 := by
  rw [inc,value_one,value_one,Nat.cast_sub hn,Nat.cast_one]
  ring

theorem win_one (hn : 0 < n) : Win n 1 := by
  rw [win_iff,fixed,inc_one hn,cost_one,value_one]
  exact ⟨rfl,rfl,toll_pos (by decide)⟩

theorem label_one (hn : 0 < n) : 1 ∈ labels n :=
  mem_labels.mpr ⟨win_one hn,by
    rw [fixed]
    have : (0:ℕ) < 3^n := by positivity
    omega⟩

theorem mass_one (hn : 0 < n) : mass n 1 = log (4/3) := by
  rw [mass_eq (label_one hn),(win_one hn).score_eq,fixed,inc_one hn,toll_one]

theorem only_one (hw : Win n x) (h : U^[n] x = 1) : x = 1 :=
  row_unique hw (win_one hw.depth) (h.trans (fixed _).symm)

lemma permanent_one : Permanent 1 := fun _ => win_one

theorem permanent_hits_one (hx : Permanent x) (h : U^[n] x = 1) : x = 1 :=
  only_one (hx (n+1) (by omega)) (by rw [iterate_succ_apply',h,U_one])

end
end Collatz.Histories
