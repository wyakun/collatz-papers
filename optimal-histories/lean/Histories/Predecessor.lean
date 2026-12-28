module

public import Histories.Rows

/-! Every unit has arbitrarily large odd unit predecessors. Their one-step tolls tend uniformly to zero with the input. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def UnitOdd (x : ℕ) : Prop := x%2 = 1 ∧ x%3 ≠ 0

lemma unit_image (x : ℕ) : UnitOdd (U x) := ⟨odd_part x,unit_end (exponent_eq x)⟩

lemma unit_iter (x : ℕ) (hn : 0 < n) : UnitOdd (U^[n] x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply']
  exact unit_image _

lemma pred_step (x : ℕ) : U (4*x+1) = U x := by
  have he : 2^(exponent x+2) * U x = 3*(4*x+1)+1 := by
    rw [pow_add,mul_comm (2^exponent x),mul_assoc,exponent_eq]
    ring
  exact (step_values he (odd_part x)).1

lemma large_pred (hy : UnitOdd y) (M : ℕ) : ∃ x, M ≤ x ∧ UnitOdd x ∧ U x = y := by
  have h : ∃ x, M ≤ x ∧ x%2 = 1 ∧ U x = y := by
    induction M with
    | zero =>
      obtain ⟨a,ha⟩ : ∃ a, legal y a := by
        rcases short_step hy.2 with h|h
        · exact ⟨1,h⟩
        exact ⟨2,h⟩
      exact ⟨prev y a, Nat.zero_le _,(legal_step ha).1,
        (step_values (legal_step ha).2 hy.1).1⟩
    | succ M ih =>
      obtain ⟨x,hx,_,h⟩ := ih
      exact ⟨4*x+1,by omega,by omega,(pred_step x).trans h⟩
  obtain ⟨x,hx,ho,h⟩ := h
  by_cases hu : x%3 = 0
  · exact ⟨4*x+1,by omega,⟨by omega,by omega⟩,(pred_step _).trans h⟩
  exact ⟨x,hx,⟨ho,hu⟩,h⟩

lemma unit_history (hy : UnitOdd y) (k : ℕ) : ∃ z, UnitOdd z ∧ U^[k] z = y := by
  induction k with
  | zero => exact ⟨y,hy,rfl⟩
  | succ k ih =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨z,_,hz,he⟩ := large_pred hx 0
    exact ⟨z,hz,by rw [iterate_succ_apply,he,h]⟩

lemma toll_small {ε : ℝ} (he : 0 < ε) : ∃ M : ℕ, ∀ x ≥ M, toll x < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  refine ⟨M,?_⟩
  intro x hx
  have h : 1/ε < (x:ℝ) := hM.trans_le (Nat.cast_le.mpr hx)
  have hp := (by positivity : (0:ℝ) < 1/ε).trans h
  apply (toll_le _).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ he).mp h]

end
end Collatz.Histories
