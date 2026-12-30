module

public import CollatzRank.Stability

/-! Long initial runs with a small rank and a moving starting value. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem all_odd_formula {N i : ℕ} (hi : i ≤ N) :
    orbit (2^N-1) i + 1 = (2:ℤ)^(N-i)*3^i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have he := ih (by omega)
    rw [show N-i = N-(i+1)+1 by omega,pow_succ',mul_assoc] at he
    have h : orbit (2^N-1) i % 2 ≠ 0 := by omega
    rw [orbit,ite_eq_right h,pow_succ,← mul_assoc]
    omega

theorem all_odd_step {N i : ℕ} (hi : i < N) :
    orbit (2^N-1) i % 2 ≠ 0 ∧ 2*orbit (2^N-1) (i+1) = 3*orbit (2^N-1) i+1 := by
  have he := all_odd_formula hi.le
  rw [show N-i = N-i-1+1 by omega,pow_succ',mul_assoc] at he
  have h : orbit (2^N-1) i % 2 ≠ 0 := by omega
  exact ⟨h,by rw [orbit,ite_eq_right h]; omega⟩

theorem all_odd_example (N : ℕ) (hN : 0 < N) :
    let x := (2:ℤ)^N-1
    0 < x ∧ tableRank x false N = 0 ∧ stateRank x N ≤ 2 ∧
    ∀ i j : ℕ, i < j → j ≤ N → orbit x i < orbit x j := by
  let x := (2:ℤ)^N-1
  have hx : 0 < x := sub_pos.mpr (one_lt_pow₀ (by decide) hN.ne')
  refine ⟨hx, Nat.eq_zero_of_le_zero ?_, ?_, ?_⟩
  · apply recurrence_central (v := fun _ => 1) (by
      intro h
      have := congrFun h ⟨0,by decide⟩
      simp at this)
    intro t ht
    have h := (all_odd_step (N := N) (i := t) (by omega)).1
    have hu : table x false t = 0 := by
      simp only [x,table,Bool.false_eq_true,ite_false,ite_eq_right h]
    simpa using hu
  · let v (j : Fin 3) : ℚ := if j.val = 0 then 3 else if j.val = 1 then -5 else 2
    apply recurrence_central (v := v) (by
      intro h
      have := congrFun h ⟨0,by decide⟩
      norm_num [v] at this)
    intro t ht
    have h₁ : 2*orbit x (t+1) = 3*orbit x t + 1 :=
      (all_odd_step (N := N) (i := t) (by omega)).2
    have h₂ : 2*orbit x (t+2) = 3*orbit x (t+1) + 1 :=
      (all_odd_step (N := N) (i := t+1) (by omega)).2
    change ∑ j : Fin 3, (orbit x (t+j.val):ℚ) * v j = 0
    norm_num [Fin.sum_univ_succ,v]
    exact_mod_cast (show orbit x t * 3 + (-(orbit x (t+1)*5) + orbit x (t+2)*2) = 0 by omega)
  · intro i j hij hj
    have step (k : ℕ) (hk : k < N) : orbit x k < orbit x (k+1) := by
      have h : 2*orbit x (k+1) = 3*orbit x k+1 := (all_odd_step hk).2
      have := orbit_pos hx k
      omega
    change orbit x i < orbit x j
    induction j, hij using Nat.le_induction with
    | base => exact step _ hj
    | succ j h ih => exact (ih (by omega)).trans (step j hj)

end
end CollatzRank
