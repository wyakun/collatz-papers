module

public import CollatzRank.FormalTable
public import Mathlib.Data.Fintype.Pigeonhole

/-! Proportional tails of the formal weighted sequence. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem twin_bits (f : ℕ → Bool) (k : ℕ) :
    ∃ s p : ℕ, 0 < p ∧ s+p ≤ 2^k ∧ ∀ i < k, f (s+i) = f (s+p+i) := by
  let w : Fin (2^k+1) → Fin k → Bool := fun s i => f (s.val+i.val)
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt w
    (by simp)
  have h (a b : Fin (2^k+1)) (h₁ : a < b) (h₂ : w a = w b) :
      ∃ s p : ℕ, 0 < p ∧ s+p ≤ 2^k ∧ ∀ i < k, f (s+i) = f (s+p+i) := by
    have hh : a.val < b.val := h₁
    refine ⟨a.val,b.val-a.val,by omega,by omega,?_⟩
    intro i hi
    rw [Nat.add_sub_of_le hh.le]
    exact congrFun h₂ ⟨i,hi⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact h u v hl he
  · exact h v u hl he.symm

variable {o : Bool} {b : ℕ → ℚ}

theorem FormalTable.step (hb : FormalTable o b) (i : ℕ) :
    feeding o b (i+1) = feeding o b i ∨
      feeding o b (i+1) = 3*feeding o b i := by
  rcases hb i with he | he <;> rw [feeding,he] <;>
    cases o <;> simp only [tableBase, tableChange, tableUnit, Bool.false_eq_true,
      ite_true, ite_false] <;> first | left; ring1 | right; ring1

theorem FormalTable.factor (hb : FormalTable o b) (s p : ℕ) :
    ∃ h ≤ p, feeding o b (s+p) = 3^h * feeding o b s := by
  induction p with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ p ih =>
    obtain ⟨h,hh,he⟩ := ih
    rcases hb.step (s+p) with ht | ht
    · exact ⟨h,by omega,ht.trans he⟩
    · exact ⟨h+1,by omega,ht.trans (by rw [he,pow_succ];ring)⟩

theorem FormalTable.tracks (hb : FormalTable o b) {s p k : ℕ} {a : ℚ}
    (hstart : feeding o b (s+p) = a*feeding o b s)
    (he : ∀ j < k, b (s+j) = 0 ↔ b (s+p+j) = 0) :
    ∀ j < k, b (s+p+j) = a*b (s+j) := by
  have hstep (j : ℕ) (hj : j < k)
      (hc : feeding o b (s+p+j) = a*feeding o b (s+j)) :
      b (s+p+j) = a*b (s+j) := by
    by_cases hz : b (s+j) = 0
    · rw [hz,(he j hj).mp hz,mul_zero]
    · rw [(hb _).resolve_left ((he j hj).not.mp hz),
        (hb _).resolve_left hz, hc]; ring
  have hc (j : ℕ) (hj : j ≤ k) : feeding o b (s+p+j) = a*feeding o b (s+j) := by
    induction j with
    | zero => exact hstart
    | succ j ih =>
      have h' := ih (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc s j,feeding,feeding,hstep j hj h',h']
      ring
  exact fun j hj => hstep j hj (hc _ hj.le)

theorem act_period {K : Type*} [Field K] (s p : ℕ) (a : K) (b : ℕ → K) (j : ℕ) :
    act (X^s*(X^p-C a)) b j = b (s+p+j) - a*b (s+j) := by
  rw [act_mul,act_X_pow]
  have ha : act (C a) b = a • b := by
    rw [act,aeval_C,Algebra.algebraMap_eq_smul_one]
    rfl
  have he : act (X^p-C a) b = act (X^p) b - act (C a) b := by
    rw [act, map_sub];rfl
  rw [he,ha,Pi.sub_apply,act_X_pow,Pi.smul_apply,smul_eq_mul,
      show j+s+p=s+p+j by omega, add_comm j s]

theorem FormalTable.tails (hb : FormalTable o b) {q : ℚ[X]}
    (hq : q ≠ 0) (h : act q b = 0) :
    ∃ s p h' : ℕ, 0 < p ∧ s+p ≤ 2^q.natDegree ∧ h' ≤ p ∧
      act (X^s*(X^p-C (3^h'))) b = 0 := by
  classical
  obtain ⟨s,p,hp,hsp,he⟩ := twin_bits (fun i => decide (b i = 0)) q.natDegree
  obtain ⟨j,hj,hstart⟩ := hb.factor s p
  have hw := hb.tracks hstart (k := q.natDegree) (by
    intro i hi
    simpa using he i hi)
  refine ⟨s,p,j,hp,hsp,hj,act_unique hq ?_ ?_⟩
  · rw [← act_mul,mul_comm,act_mul,h,map_zero]
  · intro i hi
    rw [act_period,hw i hi,sub_self]

end
end CollatzRank
