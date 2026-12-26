module

public import Records.Candidates

/-! Disjoint intervals give a long run. The distance estimate only uses mismatches before the beginning of the run. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open State Predictable

variable {s : State} {X Z b q r i j : ℕ}

def mismatches (X Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if State.bit X = State.bit Z then 0 else 1) + mismatches (T X) (T Z) i

lemma hits_eq (hs : s.holds X Z) (r : ℕ) :
    s.hits (bits X r) = (mismatches X Z r : ℝ) := by
  induction r generalizing s X Z with
  | zero => simp [hits,sumOn,mismatches]
  | succ r ih =>
    have hh := ih (step_holds hs)
    have ht : (fun j : Fin r => bits X (r+1) j.succ) = bits (T X) r := by
      funext j
      simp [bits,iterate_succ_apply]
      rfl
    unfold hits at *
    rw [sumOn,ht,show bits X (r+1) 0 = State.bit X by rfl,hh,mismatches,← State.read hs]
    cases hg : gate s <;> cases State.bit X <;> simp [other,hg]

lemma mismatches_add (X Z i j : ℕ) : mismatches X Z (i+j) =
    mismatches X Z i + mismatches (T^[i] X) (T^[i] Z) j := by
  induction i generalizing X Z with
  | zero => simp [mismatches]
  | succ i ih =>
    rw [Nat.succ_add,mismatches,mismatches,ih,iterate_succ_apply,iterate_succ_apply,Nat.add_assoc]

lemma mismatch_counts (X Z r : ℕ) :
    oddCount X r ≤ oddCount Z r + mismatches X Z r ∧
    oddCount Z r ≤ oddCount X r + mismatches X Z r := by
  induction r generalizing X Z with
  | zero => simp
  | succ r ih =>
    have h := ih (T X) (T Z)
    rw [count_first,count_first,mismatches]
    cases State.bit X <;> cases State.bit Z <;> simp <;> omega

lemma mismatch_zero (h : mismatches X Z r = 0) : bits X r = bits Z r := by
  induction r generalizing X Z with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [mismatches,Nat.add_eq_zero_iff] at h
    have he := ih h.2
    have hx : State.bit X = State.bit Z := by simpa using h.1
    funext k
    refine Fin.cases hx (fun j => ?_) k
    have hj := congrFun he j
    simp only [bits,Fin.val_succ,iterate_succ_apply] at hj ⊢
    exact hj

lemma quiet_interval (h : mismatches X Z r < q) (hl : q*b ≤ r) :
    ∃ j, j+b ≤ r ∧ bits (T^[j] X) b = bits (T^[j] Z) b := by
  induction q generalizing r X Z with
  | zero => omega
  | succ q ih =>
    rw [Nat.succ_mul] at hl
    by_cases hz : mismatches X Z b = 0
    · exact ⟨0,by omega,mismatch_zero hz⟩
    have he := mismatches_add X Z b (r-b)
    rw [Nat.add_sub_of_le (by omega)] at he
    obtain ⟨j,hj,hb⟩ := ih (X := T^[b] X) (Z := T^[b] Z) (r := r-b) (by omega) (by omega)
    refine ⟨b+j,by omega,?_⟩
    rw [Nat.add_comm b j,iterate_add_apply,iterate_add_apply]
    exact hb

theorem few_hits {J : ℕ} (hs : s.holds X Z) (hi : s.i ≤ J) (hj : s.j ≤ J)
    (h : s.hits (bits X r) < (q:ℝ)) (hl : q*b ≤ r) :
    ∃ j, j+b ≤ r ∧ bits (T^[j] X) b = bits (T^[j] Z) b ∧
      (State.run s (bits X j)).distance ≤ J+q := by
  rw [hits_eq hs] at h
  have hu : mismatches X Z r < q := by exact_mod_cast h
  obtain ⟨j,hj',hb⟩ := quiet_interval hu hl
  obtain ⟨_,he,hf⟩ := run_actual hs j
  have hd := mismatches_add X Z j (r-j)
  rw [Nat.add_sub_of_le (by omega)] at hd
  refine ⟨j,hj',hb,?_⟩
  have := mismatch_counts X Z j
  unfold distance
  omega

end
end Collatz.B2
