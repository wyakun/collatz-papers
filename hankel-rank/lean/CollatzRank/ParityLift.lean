module

public import CollatzRank.Shortcut

/-! A finite parity word can be realized by a positive integer.
The step that changes the next parity preserves all earlier bits. -/

@[expose] public section
namespace CollatzRank

theorem lift_difference (x : ℤ) {k j : ℕ} (hj : j ≤ k) :
    ∃ v : ℤ, Odd v ∧ orbit (x+2^k) j = orbit x j + 2^(k-j)*v := by
  induction j with
  | zero => exact ⟨1,by decide,by simp [orbit]⟩
  | succ j ih =>
    obtain ⟨v,hv,he⟩ := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,pow_succ',mul_assoc] at he
    have hd : orbit (x+2^k) j % 2 = orbit x j % 2 := by omega
    by_cases h : orbit x j % 2 = 0
    · refine ⟨v,hv,?_⟩
      rw [orbit,orbit,hd,ite_eq_left h,ite_eq_left h]
      omega
    · refine ⟨3*v,Odd.mul (by decide) hv,?_⟩
      rw [orbit,orbit,hd,ite_eq_right h,ite_eq_right h,
        show 2^(k-(j+1))*(3*v) = 3*(2^(k-(j+1))*v) by ring]
      omega

theorem realize_parities (f : ℕ → Prop) (N : ℕ) :
    ∃ x : ℤ, 0 < x ∧ ∀ i < N, (orbit x i % 2 ≠ 0 ↔ f i) := by
  induction N with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := ih
    by_cases ht : orbit x k % 2 ≠ 0 ↔ f k
    · exact ⟨x,hx,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
        · exact h i he
        · exact ht⟩
    refine ⟨x+2^k,by positivity,?_⟩
    intro i hi
    obtain ⟨v,⟨t,hv⟩,he⟩ := lift_difference x (Nat.le_of_lt_succ hi)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · rw [show k-i = k-i-1+1 by omega,pow_succ',mul_assoc] at he
      rw [show orbit (x+2^k) i % 2 = orbit x i % 2 by omega]
      exact h i hl
    · rw [Nat.sub_self,pow_zero,one_mul] at he
      have hflip : orbit (x+2^i) i % 2 ≠ 0 ↔ ¬ (orbit x i % 2 ≠ 0) := by omega
      tauto

end CollatzRank
