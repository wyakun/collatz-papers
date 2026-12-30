module

public import CollatzRank.TablePeriod

/-! The least preperiod and least positive period. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {x : ℤ} {s p a q : ℕ}

/-- The first repeated state occurs at a+p. -/
structure FirstReturn (x : ℤ) (a p : ℕ) : Prop where
  pos : 0 < p
  period : PeriodFrom x a p
  least : ∀ s q, 0 < q → PeriodFrom x s q → a ≤ s ∧ p ∣ q

theorem PeriodFrom.multiple (h : PeriodFrom x a p) (k : ℕ) :
    PeriodFrom x a (p*k) := by
  intro j
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+p*(k+1)+j = a+p+(p*k+j) by ring,h,← Nat.add_assoc,ih]

theorem PeriodFrom.back (h : PeriodFrom x a p) (hp : 0 < p) (w : PeriodFrom x s q) :
    PeriodFrom x a q := by
  intro i
  have hs : s ≤ a+p*s := by
    have := Nat.mul_le_mul_right s hp
    omega
  rw [Nat.add_assoc,← h.multiple s (q+i),← h.multiple s i,
    show a+p*s+(q+i) = s+q+(a+p*s-s+i) by omega,w]
  congr 1
  omega

theorem FirstReturn.of_periodic (h : OrbitPeriodic x) :
    ∃ a p, FirstReturn x a p := by
  classical
  let a := Nat.find h
  have ha : ∃ p, 0 < p ∧ PeriodFrom x a p := Nat.find_spec h
  let p := Nat.find ha
  obtain ⟨hp,hp'⟩ : 0 < p ∧ PeriodFrom x a p := Nat.find_spec ha
  refine ⟨a,p,hp,hp',?_⟩
  intro s q hq hw
  refine ⟨Nat.find_min' h ⟨q,hq,hw⟩,Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra he
  have hm : PeriodFrom x a (q%p) := by
    intro i
    rw [Nat.add_assoc,← hp'.multiple (q/p) (q%p+i),
      show a+p*(q/p)+(q%p+i) = a+q+i by have := Nat.div_add_mod q p; omega]
    exact hp'.back hp hw i
  exact (not_le_of_gt (Nat.mod_lt q hp)) (Nat.find_min' ha ⟨Nat.pos_of_ne_zero he,hm⟩)

theorem FirstReturn.before (h : FirstReturn x a p) (hq : 0 < q)
    (he : orbit x (s+q) = orbit x s) : a+p ≤ s+q := by
  obtain ⟨ha,hp⟩ := h.least _ _ hq (return_period he)
  exact Nat.add_le_add ha (Nat.le_of_dvd hq hp)

theorem not_fixed (hx : 0 < x) (a : ℕ) : ¬ PeriodFrom x a 1 := by
  intro h
  have hp := orbit_pos hx a
  have he : orbit x (a+1) = orbit x a := h 0
  rw [orbit] at he
  split at he <;> omega

theorem state_binomial (h : PeriodFrom x a p) :
    act (X^a*(X^p-C (1:ℚ))) (fun i => (orbit x i:ℚ)) = 0 := by
  funext j
  rw [act_period,h,one_mul,sub_self,Pi.zero_apply]

theorem period_of_states
    (h : act (X^a*(X^p-C (1:ℚ))) (fun i => (orbit x i:ℚ)) = 0) :
    PeriodFrom x a p := by
  intro j
  have he := congrFun h j
  rw [act_period,one_mul,Pi.zero_apply,sub_eq_zero] at he
  exact_mod_cast he

def cycleEvens (x : ℤ) (a p : ℕ) : ℕ := evenCount x (a+p) - evenCount x a

theorem table_binomial_exact (o : Bool) (h : PeriodFrom x a p) :
    act (X^a*(X^p-C (3^cycleEvens x a p))) (fun i => (table x o i:ℚ)) = 0 := by
  let b (i : ℕ) : ℚ := table x o i
  have hb : FormalTable o b := by
    intro t
    rw [feeding_match (x := x) (o := o) (b := b) (L := t) (fun _ _ => rfl) t le_rfl]
    cases o <;> by_cases he : orbit x t % 2 = 0 <;>
      simp only [b,table,tableUnit,he,Bool.false_eq_true,ite_true,ite_false] <;> norm_num
  have hef (i : ℕ) : feeding o b i = scale3 x i :=
    feeding_match (x := x) (o := o) (b := b) (L := i) (fun _ _ => rfl) i le_rfl
  have hc : feeding o b (a+p) = (3:ℚ)^cycleEvens x a p * feeding o b a := by
    rw [hef,hef,scale3,scale3]
    push_cast
    rw [← pow_add,cycleEvens,Nat.sub_add_cancel (evenCount_window x a p).1]
  have hw (i : ℕ) : b (a+i) = 0 ↔ b (a+p+i) = 0 := by
    unfold b
    rw [table_zero_iff,table_zero_iff,h]
  funext i
  rw [act_period,Pi.zero_apply,sub_eq_zero]
  exact hb.tracks (k := i+1) hc (fun l _ => hw l) i (by omega)

theorem table_binomial (o : Bool) (h : PeriodFrom x a p) :
    ∃ c : ℚ, c ≠ 0 ∧ act (X^a*(X^p-C c)) (fun i => (table x o i:ℚ)) = 0 :=
  ⟨_,pow_ne_zero _ (by norm_num : (3:ℚ) ≠ 0),table_binomial_exact o h⟩

theorem period_of_table {o : Bool} {c : ℚ} (hc : c ≠ 0)
    (h : act (X^a*(X^p-C c)) (fun i => (table x o i:ℚ)) = 0) :
    PeriodFrom x a p := by
  apply return_period
  apply parity_unique
  intro i
  have he := congrFun h i
  rw [act_period,Pi.zero_apply,sub_eq_zero] at he
  have hz : (table x o (a+p+i):ℚ) = 0 ↔ (table x o (a+i):ℚ) = 0 := by
    rw [he, mul_eq_zero]
    simp [hc]
  rw [table_zero_iff,table_zero_iff] at hz
  tauto

end
end CollatzRank
